import {run} from './common.mjs';
await run('A. step with nextStep and redirectUrl', {a:{redirectUrl:'https://example.com/done',nextStep:'b'},b:{}});
await run('B. two steps pointing at each other (a->b->a), nothing waits for the client', {a:{nextStep:'b'},b:{nextStep:'a'}});
await run('C. nextStep names a step that does not exist', {a:{nextStep:'nowhere'}});
await run('D. templated step that chooses nextStep from a variable (go="b")', {a:{stepTemplate:{type:'jsonata',template:'{"nextStep": go}'}},b:{}}, {variables:{go:'b'}});
