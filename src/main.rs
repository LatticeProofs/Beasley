fn main() {
    if let Err(e) = longfellow_zk::qfrs::benchmark::run(std::env::args().skip(1).collect()) {
        eprintln!("Beasley: {e}");
        std::process::exit(1);
    }
}
