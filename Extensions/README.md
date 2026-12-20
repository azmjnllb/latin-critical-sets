# 第Ⅲ期 Lean 追補

既存の Latin-Phase-III/Formal 15本に23本を追加。Lean 4.36.0 と標準ライブラリを使用。本版には基礎部分と追補をともに収録した。

## 検証

ZIPを展開した場合も Extensions と Latin-Phase-III を隣り合わせに置く。Lean 4.36.0 と Python 3.10 以上の環境で Extensions 内から実行する。

~~~powershell
py -X utf8 recheck.py
~~~

macOS / Linux では python3 -X utf8 recheck.py。空の一時ディレクトリに必要なソースと表だけをコピーし、全38本をコンパイルする。警告や sorryAx、想定外の公理があれば停止する。成功時の記録は [recheck.log](recheck.log)。generate.py は表の再生成用で、検証には不要。実行すると tiles.txt と centers.txt を上書きする。

## 定理の読み方

Third.Critical n p は三つ組のリスト p が唯一完成を持ち、どの項の削除も唯一性を失わせることをいう。完成の並び順は無視する。元の Standard.lean の Third.ordinary により、通常の行・列・数字による表現で唯一解と各削除の別解を得る。

1. [ConjectureTwo](ConjectureTwo.lean) の Third.conjectureTwoFalse は有理数 a/b に対する整数比較を使う。9,216次で a=13、b=1 とすれば、必要な欠損は少なくとも 1,594,323。しかし実際には 882,688 以下。さらに [Orders](Orders.lean) の Series.powerTwo は N=2^16 で欠損が 3^16 未満と証明する。後者は対数の近似も有理数による判定も不要。
2. [Upper](Upper.lean) の Count.upper は N≥64 の全既約集合に対して max(0,4N−D)²<324N を示す。ここで D はその集合の空き数。平方根を取れば D>4N−18√N。行・列・数字の役割を循環し、空きの集中する3点を除いた後の二重計数から矛盾を導く。原稿の上位4点を並べる箇所は、空きが3以下の線の存在を使って短縮した。
3. [Family](Family.lean) の Series.family と multiples は全ての正の64の倍数について (N−32)(N−64) 個以上を保証する。Orders の infiniteSeries はこのうち N≥9,216 の全てで D²<N³ を示す。
4. Orders の allOrders は N≥2,901 で q=54+((N−86) mod 64) を使い、(N−q)(N−2q) 個以上を保証する。large は N≥123,201 の全位数で反例を与える。[Maximum](Maximum.lean) の IsLcs は達成例と全既約集合への上界を同時に要求する。combined は最大値の存在と N≤N²−lcs(N)<351N、さらに上記の両側の精密な評価を同じ最大値に対して示す。第Ⅳ期の結果や既知の 3N−3 評価を引用せずに線形オーダーが従う。
5. Orders の small は h=16、q=27、m=407 で lcs(6539)≥42,230,320 と D²<N³ を示す。[Bean の33次の先行例](https://richardbean.id.au/oeis.html)があるため、6,539次は本構成の例として扱う。

## 共通構成と検証範囲

Offsets から Layout で奇数 m 個の群を扱い、(i,i+2d,i+d) を m を法として配置する。中心の大きさを q=h+r として、d=0 で h 点、1≤d≤r で各1点を使う。Transport と Placement は空き集合の唯一性を保ったまま座標を移す。MoveMany と Protect は各ヒントの削除で別解を作る。Family の productBound が既約化と計数を結ぶ。

上界 Count.upper とその系 gap9216 は propext、Classical.choice、Quot.sound のみ。構成側は native_decide による有限検査を使うため、Lean のネイティブコンパイラも信頼する。Python が生成する表の正しさは Lean 内で検査する。各定理の依存件数はログ末尾を参照。依存には重複があり、件数を定理間で合計することはできない。

原稿の一般の h に対するマッチング分解、任意の q≥54 への埋め込み、表を使わない h=64 の別証明は含めない。h=16,32 の6枚の局所表と q=27,32,54〜117 の66枚の中心表で必要な場合を尽くした。実数冪や対数を扱う解析学の定理も含めていない。
