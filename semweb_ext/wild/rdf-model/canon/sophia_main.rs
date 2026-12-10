use sophia::api::prelude::*;
use sophia::api::dataset::Dataset;
use sophia::c14n::rdfc10;
use sophia::inmem::dataset::LightDataset;
use sophia::turtle::parser::nq;
use sha2::{Sha256,Digest};
use std::{fs,collections::BTreeMap};
fn main(){
 for name in ["issue233","champin","hafeok_iri","control"]{
  let mut fs_:Vec<_>=fs::read_dir(format!("../../data/{}",name)).unwrap().map(|e|e.unwrap().path()).collect(); fs_.sort();
  let mut c:BTreeMap<String,u32>=BTreeMap::new();
  for f in fs_{
    let txt=fs::read_to_string(&f).unwrap();
    let d:LightDataset=nq::parse_str(&txt).collect_quads().unwrap();
    let mut buf:Vec<u8>=Vec::new();
    let h= match rdfc10::normalize(&d,&mut buf){ Ok(_)=>{ let out=String::from_utf8(buf.clone()).unwrap(); let mut ls:Vec<&str>=out.lines().collect(); ls.sort(); let s=ls.join("\n")+"\n"; Sha256::digest(s.as_bytes()).iter().map(|b|format!("{:02x}",b)).collect::<String>()[..12].to_string()}, Err(e)=>format!("ERR {e}")};
    *c.entry(h).or_insert(0)+=1;
  }
  println!("sophia_c14n 0.10.0 {} {} distinct {:?}",name,c.len(),c);
 }
}
