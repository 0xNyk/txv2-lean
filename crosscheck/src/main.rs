// Cross-check txv2-lean conformance vectors against the Agave transaction-view
// parser: agave-transaction-view 10.1.0 @ c166a83a (blueshift-gg/agave-sdk),
// with typed-signature from blueshift-gg/solana-sdk @ 68650ae7.
//
// transaction-view checks framing only plus a few structural rules. It does NOT
// enforce the SIMD-0791 byte-size limit (runtime transaction_limits does) and
// does NOT enforce the SIMD-0385 cap of 12 signatures or the SIMD-0385
// heap-size value check. It rejects invalid
// config masks while parsing, whereas the Lean model reports them as
// sanitization failures. The comparison below accounts for those stage
// differences explicitly.
use agave_transaction_view::transaction_view::TransactionView;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn main() {
    let path = std::env::args().nth(1).unwrap_or("../vectors/conformance.json".into());
    let doc: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let (mut checked, mut agree, mut skipped) = (0, 0, 0);
    for v in doc["vectors"].as_array().unwrap() {
        let id = v["id"].as_str().unwrap();
        if v["category"] == "compact-u16" {
            skipped += 1;
            continue;
        }
        let bytes = unhex(v["hex"].as_str().unwrap());
        let san = TransactionView::try_new_sanitized(bytes.clone());
        let unsan = TransactionView::try_new_unsanitized(bytes.clone());
        let lean_parse = v["decoded"]["parse"].as_str().unwrap();
        let lean_err = v["decoded"]["error"].as_str().unwrap_or("");
        let lean_san = v["decoded"]["sanitize"].as_str().unwrap_or("");
        let lean_parse_ok = lean_parse == "ok";
        let mask_rule = lean_san == "configMaskInvalid";
        let sig_cap = lean_san == "tooManySignatures";
        let heap_rule = lean_san == "heapSizeInvalid";

        // Framing: Rust unsanitized parse succeeds iff Lean parse succeeds,
        // except invalid config masks, which Rust rejects while parsing.
        let framing_ok = if mask_rule { unsan.is_err() && lean_parse_ok } else { unsan.is_ok() == lean_parse_ok };
        // Structure: Rust sanitized parse succeeds iff Lean parse+sanitize succeed,
        // except the 12-signature cap, which transaction-view does not enforce.
        let lean_struct_ok = lean_parse_ok && lean_san == "ok";
        // The SIMD-0385 heap-size value check is also left to the runtime, not transaction-view.
        let struct_ok = if sig_cap || heap_rule { san.is_ok() } else { san.is_ok() == lean_struct_ok };

        // Field agreement when both parse.
        let mut fields = String::from("-");
        let mut fields_ok = true;
        if let Ok(view) = &unsan {
            let msg_len = view.message_data().len() as u64;
            let sigs = view.num_signatures() as u64;
            let ver = format!("{:?}", view.version());
            let l_msg = v["decoded"]["messageBytes"].as_u64().unwrap();
            let l_sigs = v["decoded"]["numRequiredSignatures"].as_u64().unwrap();
            let l_ver = v["decoded"]["versionByte"].as_u64().unwrap();
            let ver_ok = (ver == "V1" && l_ver == 129) || (ver == "V2" && l_ver == 130);
            fields_ok = msg_len == l_msg && sigs == l_sigs && ver_ok;
            fields = format!("version={ver} sigs={sigs} msg_len={msg_len}");
        }
        let ok = framing_ok && struct_ok && fields_ok;
        checked += 1;
        if ok { agree += 1; }
        let note = if mask_rule {
            " [config mask rejected at parse by Rust, at sanitize by Lean]"
        } else if sig_cap {
            " [12-signature cap not enforced by transaction-view; enforced by runtime limits]"
        } else if heap_rule {
            " [heap-size value check not enforced by transaction-view; enforced by runtime limits]"
        } else {
            ""
        };
        println!(
            "{} {id} bytes={} lean=parse:{lean_parse}{} sanitize:{} | rust unsanitized={} sanitized={} {fields}{note}",
            if ok { "agree   " } else { "DISAGREE" },
            bytes.len(),
            if lean_err.is_empty() { String::new() } else { format!(":{lean_err}") },
            if lean_san.is_empty() { "-" } else { lean_san },
            if unsan.is_ok() { "ok" } else { "err" },
            if san.is_ok() { "ok" } else { "err" },
        );
    }
    println!("checked={checked} agree={agree} skipped_compact_u16={skipped}");
    if agree != checked { std::process::exit(1); }
}
