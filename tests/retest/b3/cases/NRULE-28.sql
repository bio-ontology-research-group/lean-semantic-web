CREATE TABLE emp(name, dept, salary);
INSERT INTO emp VALUES ('e1','d',100),('e2','d',100),('e3','d',400);
SELECT dept, COUNT(salary) n, SUM(salary) sum, AVG(salary) avg, COUNT(DISTINCT salary) nDistinct, SUM(DISTINCT salary) sumDistinct FROM emp GROUP BY dept;
