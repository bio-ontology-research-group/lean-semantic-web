import tags from 'language-tags';
for (const t of ["zh-cmn-yue","zh-yue","zh-cmn-Hans-CN","en-GB-oed","zh-cmn","en-xx","de-DE-1901-1901"]) {
  const tg = tags(t); console.log(t, 'valid=' + tg.valid(), tg.valid() ? '' : JSON.stringify(tg.errors().map(e => e.message)));
}
