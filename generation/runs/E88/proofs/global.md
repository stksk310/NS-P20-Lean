# 非中点色が単独列の一欄だけを占めるときの有限帰着

## 主張と量化

任意の相異なる元の五原子で最小生成された概対称数値半群 S について、真のフロベニウス数 F、真の非 F 擬フロベニウス数全体 B、型 \(1+|B|\ge6\)、元の五座標による全ての \(|Z_S(F+s)|\ge3\) を仮定する。原子 s の臨界指数を \(\alpha_s=\min\{n>0:ns\in\langle G\setminus\{s\}\rangle\}\)、\(C_s=\alpha_s s,\ D_s=C_s-s,\ K_s=\{t\in G:D_s-t\in B\}\) とする。\(U(V)\) は V の全表示の支持の合併である。

**必要条件。** 真の相異なる \(p,q\in B\) が \(p+q=F\) を満たし、この相補対の色が五列全体で一欄だけ、すなわち
\[
    \#\{(s,t):D_s-t\in\{p,q\}\}=1
\]
であるとする。この欄を \(p+a=D_x\) とし、さらに \(K_x=\{a\}\) とする。残る三原子を i,j,k と命名すれば、下表の12通りの支持表のいずれかを満たす命名がある。各表では、少なくとも一つの極小な語族の選択が別記の残余33通りに属する。型、重複度、係数、表示数の上限を用いない。この主張は中点と異色二欄の列に直接は適用しない。

## 1　全ての半群を含む有限集合

十欄を P 層 \(U(p+s)\)、Q 層 \(U(q+s)\) の順、各層内を s=a,x,i,j,k の順に置く。各帰還は入力原子を含み得ない。一支持の帰還は D に一致する。実際 \(f+s=h y\) が一支持なら \(h<\alpha_y\) であり、\((h+1)y=s+(f+y)\) が y を避けて書けるため \(h=\alpha_y-1\) である。逆に D は、異なる表示があれば共通部分を引いて臨界指数の最小性に反するから、純冪一語である。従って P 層の a が x 一支持、九欄が二支持以上。既往の単位帰還の排除により最初の x 係数は2以上である。

\(t\in U(p+s)\) と \(s\in U(q+t)\) は、両語を足して s と t を消せば F が表されるため両立しない。よって十欄の支持数の和は高々20、三支持は高々一欄となる。また \(t\in\{i,j,k\}\) に対して \(D_x-t\notin S\cup B\) なので \(q+t-a=F-(D_x-t)\in S\) である。実際に和が F の双方が S 外なら双方が正かつ F 未満で概対称性を使える。従って Q 層のこの三欄に a は必ず出る。

生成側では P 層の残り四欄を二支持又は三支持から取り、合計10以下とする。Q 層では同時に使えない原子と入力を除き、残りを一つも削らないか一つだけ削る。合計が19以上であり、これで尽くす。各欄二支持以上と三欄の a を要求する。i,j,k の同時置換で辞書順最小の表を採ると104通り。支持の文字順は axijk で、辞書比較はその文字列への通常の Python の比較とする。

二支持は共存する語があればそれを取り、無い場合に限り二つの純冪を取る。この二原子を y,z とすると次数は \(C_y=C_z\)。実際 y 純冪の係数は z 純冪があるため臨界以上で、超過なら臨界部分を置換して混合語を得る。z も同様。従って別のこの種の二支持と交われば次数も完全な支持も一致する。その場合、同層の異なる入力同士と反対層の同じ入力同士は許されない。また x を含むなら \(C_x=a+(p+x)\) より相手は a で、\(p+x=C_a-a=D_a\) が第二の欄になるから許されない。

三支持は実際の語を選んで合併を実現し、冗長な語を除く。各語に固有の原子があり、三支持一語、相異なる二支持語二つ、二支持とその外の一支持、三つの一支持で尽きる。これらの選択を左から並べ、各欄内の語の支持文字列は通常の辞書順に + で結ぶ。全表で4,304通り。完全な表示を選択した語だけに制限する議論は行わない。

## 2　生成する反射条件

各選択語からその入力を引いた形式和を行とする。実際の数値は p 又は q。負の一行を取り、その層の一行を含む正の二行を足せば p 又は q、さらに必要に応じ二正一負の結果と相補の第三行を足して F も作れる。全て S 外である。p 又は q の場合、さらに \(+s-t\) を加えても当該層の s の**完全支持**に t が無ければ S 外である。よって得た形式和の五原子の係数のどれかは負である。

一座標で正の行からの未知係数の出現が \(u_1,\ldots,u_N\)、負の一行からの係数が v（不在なら0）、他の定数項が c なら、その座標が負であるには
\[
     N=0\implies 0-v\le-1-c,\qquad
     N>0\implies u_j-v\le-N-c\quad(1\le j\le N)
\]
が必要である。他の出現は各々1以上だから、同じ係数の重複にも通用する。

生成側は符号式の一部を選び、差分上界の推移閉包で五座標の枝を調べる。新たな条件がなければその式を飛ばし、既に矛盾する座標を省略し、可能な座標が少ない式から再帰する。数値上の番兵は探索用であり係数の上限には使えない。検証する対象は出力した木だけである。負の行番号、正の行番号列、加算原子、減算原子、子の辞書からなる節点について、子のある座標は上式を引き継いで再帰し、子のない座標は全経路の下限・差分条件が矛盾することを要求する。実現する正整数係数系なら毎回負になる座標を一つ選べるため、有限な木がこの検査を通ることと両立しない。専用の独立消費者が各座標の正閉路と全表・選択の完全性を生成側と分離して検査する。論証と詳細仕様は [消費側 §§1–4](consumer.md) による。

## 3　結果

通常及び実際の Python -O で同一の証明書を生成した。両モードで独立消費者が全104表、4,304選択を復元し、4,271選択の木の計117,687節点（最大深さ58）を検査した。null は閉鎖に含めない。表番号は証明書の記録順で0始まり、右端は残る選択数である。

| 番号 | P 層 | Q 層 | 残余 |
|---:|---|---|---:|
| 9 | `x ai jk ai xj` | `ik ij ak ax axj` | 3 |
| 10 | `x ai jk aik xj` | `ik ij ak ax ax` | 7 |
| 21 | `x ai jk ak xj` | `ik ij ak ax ax` | 1 |
| 25 | `x ai jk axk ij` | `ik ik aj ax ax` | 3 |
| 27 | `x ai jk ik xj` | `ijk ij ak ax ax` | 7 |
| 28 | `x ai jk ik xj` | `ik ij ak ax ax` | 1 |
| 29 | `x ai jk ik xj` | `jk ij ak ax ax` | 1 |
| 30 | `x ai xj ak ij` | `ik jk aj ax ai` | 1 |
| 32 | `x ai xj ak ij` | `ik jk aj ax axi` | 3 |
| 40 | `x aij jk xk ai` | `ij ik aj ak ax` | 4 |
| 98 | `x ij jk xk ai` | `ij ik aj ak ax` | 1 |
| 100 | `x ij jk xk ai` | `xij ik aj ak ax` | 1 |

### 残る選択の全リスト

各行は表番号とその十欄の選択を示す。

~~~text
9 x ai jk ai xj ik ij ak ax axj
9 x ai jk a+i xj ik ij ak ax axj
9 x a+i jk ai xj ik ij ak ax axj
10 x ai jk aik xj ik ij ak ax ax
10 x ai jk ai+ak xj ik ij ak ax ax
10 x ai jk ai+ik xj ik ij ak ax ax
10 x ai jk ak+ik xj ik ij ak ax ax
10 x ai jk a+ik xj ik ij ak ax ax
10 x ai jk ak+i xj ik ij ak ax ax
10 x a+i jk aik xj ik ij ak ax ax
21 x a+i jk ak xj ik ij ak ax ax
25 x ai jk axk ij ik ik aj ax ax
25 x ai jk axk ij ik i+k aj ax ax
25 x ai jk axk ij i+k ik aj ax ax
27 x ai jk ik xj ijk ij ak ax ax
27 x ai jk ik xj ijk i+j ak ax ax
27 x ai jk ik xj ij+ik ij ak ax ax
27 x ai jk ik xj ij+jk ij ak ax ax
27 x ai jk ik xj ik+jk ij ak ax ax
27 x ai jk ik xj i+jk ij ak ax ax
27 x ai jk ik xj ik+j ij ak ax ax
28 x ai jk ik xj ik ij ak ax ax
29 x ai jk ik xj jk i+j ak ax ax
30 x ai xj ak ij ik jk aj ax ai
32 x ai xj ak ij ik jk aj ax axi
32 x ai xj ak ij ik jk aj ax ai+ax
32 x ai xj ak ij ik jk aj ax ai+x
40 x aij jk xk ai ij ik aj ak ax
40 x ai+aj jk xk ai ij ik aj ak ax
40 x aj+ij jk xk ai ij ik aj ak ax
40 x aj+i jk xk ai ij ik aj ak ax
98 x ij jk xk ai ij ik aj ak ax
100 x ij jk xk ai xij ik aj ak ax
~~~

この残余集合は必要条件であり、各表の実現可能性を主張しない。

## 直接資料

| リポジトリ相対パス | バイト | SHA-256 | 実読範囲と役割 |
|---|---:|---|---|
| research/runs/E82_STRATEGY/proofs/orbits.md | 7479 | 307441451dec0ed61173655624739be921ea7125c9f61d60ec826dec8dd814a1 | 全文。§§1–3 の一支持同定と相補支持。本文でも再証明 |
| research/runs/E82_STRATEGY/proofs/extremes_v2.md | 5231 | 59a2827b3daa397f5a4b1733e327d5d03015389c3dfd5619f1f02d2f548b2956 | 全文。冒頭の単位帰還排除のみ継承 |
| research/runs/E88/checks/global_domain.py | 1971 | c96a2a47bad5f2467746ede8fc3bbce26a4628d3736c345f7284ecc72564a780 | 全文。支持と語族の生成 |
| research/runs/E88/checks/global_generate.py | 5110 | e519a9a41132bcad18a4f3785fb272fdd471fd6b7d83a16cb53a90fcda117351 | 全文。差分制約による木の生成 |
| research/runs/E88/checks/global_run.py | 1125 | 4b3126119a91135814298c40adf6d4566ba6b71b80b5d2e2065067f132009dba | 全文。実行制限と出力保存 |
| research/runs/E88/checks/global_certificate.json | 3066035 | 7aa941ff4324728ac941fdc3b6a1b3f66ada9efce12f479e3149a5c382f52e5c | 全件を機械読取。生成証明書、null 全件を抽出。手で全節点を読んだとはしない |
| research/runs/E88/proofs/consumer.md | 9048 | 8b9d31eef0fc819339cc9915469f0159cd6fc6aaa1338b5f2a10fd99390af989 | 全文。独立消費者の原理 |
| research/runs/E88/checks/independent.py | 7152 | 84c0807dc98ca7d082fc561e2c1163db2db617afa93856291ee59c3a3c42ff35 | 全文。独立消費者の検査対象 |
| research/runs/E88/receipts/global_O0.json | 906 | e75bbfa341972e799afcd5ae1b9be835e42fb2b7d21cee41d5b97809284f6ad2 | 全文。通常生成 |
| research/runs/E88/receipts/global_O1.json | 916 | 5098e4adb980e5fe92ae9a80446d0157f0786a5a98ae98ee688b04db0772c2c2 | 全文。実 -O 生成 |
| research/runs/E88/receipts/independent_O0.json | 2079 | d5c14cbb976ddb061855526c74377dbf5d101ef3bf5ccdcf18f6da7ad83f4c25 | JSON 全体を読み、終了値・出力集計・残余を機械照合。独立消費 |
| research/runs/E88/receipts/independent_O1.json | 2089 | 51c043b6662f701e45b2679cd463878122de4d3f2348f748648ff7003859b0b3 | JSON 全体を読み、終了値・出力集計・残余を機械照合。実 -O 独立消費 |
