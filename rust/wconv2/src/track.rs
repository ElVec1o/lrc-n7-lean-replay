fn track(f: &F) { let mut m = 0u64; for t in 0..=NVMAX { let a = f[t].unsigned_abs(); m = m.max(a.min(u64::MAX as u128) as u64); } MAXC.fetch_max(m, std::sync::atomic::Ordering::Relaxed); }
