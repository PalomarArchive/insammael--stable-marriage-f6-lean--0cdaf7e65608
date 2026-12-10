# Challenge.lean (v02 Palomar) 진술 검토 보고서

대상: `Challenge.lean` (검토 당시 판, 120줄 전체)
원고: 원고 tex 파일(SHA-256 `687240613dce58f243cb8c6f06a79bec96b04c3bde498e138cb7fa6c475dd14b`)
증명(Solution, Lean/)은 열지 않았다. 진술과 원고만 대조했다.

## 1. 판정

**고칠 곳 있음** (치명적 문제 없음). Lean 코드의 진술은 정확하고 공허하지 않다. 고칠 것은 모두 docstring·설명·원고 연결 수준이다. 코드 자체를 바꿔야 하는 것은 없다(선택 사항 2건만 있다).

## 2. 지적 목록

심각도: [중] 등록 전에 고치기를 권한다. [하] 고치면 좋다.

**지적 1 [중] — T2의 원고 대응이 원고에 한 문장으로 존재하지 않는다.**
- 위치: Challenge.lean 109–116행, 15–20행, 22–26행.
- 문제: `execution_totalAntichains_le_48`(H6+HSHARE+HEXEC ⟹ 반사슬 ≤ 48)은 원고의 어떤 정리와도 글자 그대로 같지 않다. 원고에서는 Cor 2.4(|R|≤15, 원고 313–322행), Cor 2.5(폭 ≤3, 324–334행), Thm 3.2(CI2, 398–415행), Thm 4.8(775–797행)을 이어 붙여야 나온다. 그리고 HEXEC(ConvexExecution/TokenRun)는 원고에 "정의·명제"로 나오지 않는다. Lemma 2.1(216–243행)과 Lemma 2.2의 증명 첫 두 문단(261–272행)에 서술로만 흩어져 있다. 원고 verification note(988–1020행)와 S1–S6도 이 두 정리(T1, T2)를 언급하지 않는다. 공개 등록 뒤 독자가 "무엇과 비교하라는 것인가"를 물으면 답이 Challenge의 모듈 docstring 밖에 없다. 모듈 docstring의 "Theorems 3.2 and 4.8 together with Lemma 2.1 and the token model of Lemma 2.2"(19–20행)도 Cor 2.4, 2.5와 Prop 3.1(N=6)을 빠뜨렸다.
- 근거: 위 원고 행 번호. 원고 996행("실제 회전에서 토큰 모형으로의 연결은 Lean이 아니라 원고에서 다룬다")은 방향은 맞으나 HEXEC의 정확한 내용을 말하지 않는다.
- 수정안: (a) 모듈 docstring 19–20행을 다음으로 바꾼다.
  "This is the formal core of the paper's Corollaries 2.4–2.5, Theorem 3.2 and Theorem 4.8 for an abstract support map; `HEXEC` abstracts Lemma 2.1 together with the first part of the proof of Lemma 2.2 (the convex window is executed as a token run), and is proved in the paper, not here, for the rotations of an actual instance."
  (b) 원고 7절 Verification note와 보충 S6에 같은 문장을 넣어, 등록 진술과 원고 사이의 대응을 원고 안에서 닫는다(등록 후 원고 수정은 가능하므로 Lean보다 쉽다).

**지적 2 [중] — HEXEC가 원고보다 약하다는 사실과 숨은 함의가 docstring에 없다.**
- 위치: 87–107행(TokenRun, ConvexExecution), 22–24행.
- 문제 (a): `ConvexExecution`의 열거 `e : Fin Q.card ≃ Q`는 Q의 부분 순서에 대한 선형 확장일 것을 요구하지 않는다. 원고 Lemma 2.1은 "선형 확장"(218–219행)이다. 가정이 원고보다 약하므로 정리는 더 강하다(안전한 방향). 그러나 docstring이 "listed by e"라고만 해서 독자가 선형 확장이라고 오해하거나, 반대로 빠졌다고 의심하게 된다.
- 문제 (b): `rank : B → W → ℕ`은 임의 함수이며 실행(Q)마다 달라질 수 있다. 원고의 선호 순위(고정된 남성 선호)보다 약하다. 역시 안전한 방향이지만 말해야 한다.
- 문제 (c): 토큰 집합 W를 참가자 집합 B 자신(같은 타입)으로 잡았다. 원고의 W는 B(Q)에 짝지어진 여성 집합이므로 크기 b의 집합이라는 점만 쓰이며 동치이다. 설명이 없다.
- 문제 (d): `HMIN`과 `ConvexExecution`을 단일원소 볼록집합 {ρ}에 적용하면 모든 ρ에 |supp ρ| ≥ 2가 따른다. 이것이 폭 ≤ 3(원고 330–333행, "각 지지집합 크기 ≥ 2")의 숨은 입력이다. 별도 가정이 아니라 HEXEC에 숨어 있다.
- 수정안 (ConvexExecution docstring 교체):
  "Every order-convex set `Q` of rotations is executed as a token run on the men `supportUnion supp Q`: `e` lists the rotations of `Q` in some order (the order is *not* required to be a linear extension, which only weakens the hypothesis), and step `i` is a rotation with male support `supp (e i)`. The ranks `rank` are arbitrary natural numbers chosen per run (only strict worsening along the run is required), and the token set is identified with the participant set. Applying this to singletons forces `2 ≤ (supp ρ).card` for every `ρ`."
  TokenRun docstring에는 "`state i` is a bijection from participants to tokens"를 추가한다.

**지적 3 [하] — 정리 T2에 docstring이 없다.**
- 위치: 109행.
- 문제: 대표 정리인데 `exists_profile_with_48_stable_matchings`(55–56행)와 달리 docstring이 없다. Palomar 규칙("주 주장을 빠짐없이 진술")은 만족하지만 읽는 사람에게 가정의 뜻을 알려 주지 않는다.
- 수정안: "Upper bound for the number of antichains of a finite poset `R` equipped with a male-support map `supp` into at most six men: if rotations with intersecting supports are comparable (`HSHARE`) and every order-convex set of rotations admits a token execution (`HEXEC`), then `R` has at most `48` antichains, the empty antichain included. This is the abstract poset-and-token part of the bound `f(6) ≤ 48`; the passage from the rotations of an actual instance to these hypotheses, and the correspondence between stable matchings and antichains, are not formalised."

**지적 4 [하] — 표준 개념 대신 자작 `antichain`을 쓴다(동치이므로 위반은 아님).**
- 위치: 68–74행.
- 문제: `antichain s := ∀ x∈s, ∀ y∈s, x ≤ y → x = y`는 Mathlib `IsAntichain (· ≤ ·) (↑s : Set V)`과 동치이다(서로 다른 x,y에 대해 x≤y도 y≤x도 불가, 대칭이라 x≤y→x=y와 같다). 규칙의 "표준 개념 대신 대리 개념" 문구에 걸릴 수 있다. 원고도 빈 반사슬 포함으로 센다(원고 461행, 796행의 16 = 1+15). Lean의 `antichains`/`totalNumberOfAntichains`도 빈 집합을 포함하므로 일치한다.
- 수정안(선택): `Finset.univ.filter (fun s => IsAntichain (· ≤ ·) (s : Set V))`로 바꾸고 `antichain`을 없앤다. 바꾸면 Solution도 다시 확인해야 하므로 위험이 있다. 바꾸지 않는다면 docstring에 "equivalent to `IsAntichain (· ≤ ·)` on the underlying set"를 추가한다. (추천: 후자.)

**지적 5 [하] — 보조 정의가 많다.**
- 위치: 69–107행. 정의 7개(`antichain`, `antichains`, `totalNumberOfAntichains`, `supportUnion`, `OrderConvex`, `TokenRun`, `ConvexExecution`).
- 문제: "정의보다 정리 진술을 선호"에 반하나 모두 docstring이 있고 의미가 평이하다. `supportUnion`은 `Q.biUnion supp`의 별칭일 뿐이고 `totalNumberOfAntichains`는 `(antichains V).card`의 별칭이다. `OrderConvex`는 Mathlib `Set.OrdConnected`와 가깝다(Finset ↔ Set 변환 필요). 위반이라기보다 권고 수준.
- 수정안: 그대로 두어도 된다. `TokenRun`의 필드(`support`, `state`, `rank`, `HMIN`, `HOUT`, `HWORSE`)에 한 줄씩 docstring을 달면 읽기 쉽다.

**지적 6 [하] — T1은 "정확히 48"이 아니라 "≥ 48"이다.**
- 위치: 55–59행, 원고 S8(1287–1365행).
- 문제: 원고 S8은 DS_3가 정확히 48개를 가진다고 쓰고, Lean은 `48 ≤ card`이다. 상한 정리와 합치면 f(6)=48이므로 문제는 아니다. 다만 docstring 55–56행은 "at least 48"로 정확히 쓰여 있고, 구체적으로 DS_3을 쓴다는 것은 존재 진술이라 Challenge에서는 보이지 않는다. docstring의 "(the instance DS_3 …)"는 증명이 쓰는 사례의 설명일 뿐 진술이 아님을 밝혀 두면 정확하다.
- 수정안: "(for instance, `DS_3` of Benjamin, Converse and Krieger; the statement itself is only existential)".

**지적 7 [하] — 모듈 docstring 서식.**
- 위치: 22–24행.
- 문제: 24행이 100자 이상이고 문단이 한 줄로 이어져 있다. 내용은 정확하다. 두 번째 문단(22–26행)의 HSHARE 설명 "shared-agent comparability"는 원고 Claim 4.6(남녀 모두)의 남성 지지집합 특수화인데, 이를 명시하지 않는다(207–208행은 "agent").
- 수정안: 줄바꿈하고 "`HSHARE` is the male-support case of the shared-agent comparability …"로 쓴다.

## 3. A. 재진술 표 (코드 기준)

| 대상 | Lean 코드가 말하는 것 | docstring과의 차이 |
|---|---|---|
| `Profile n` | 남성 m마다 일대일 대응 `menRank m : Fin n ≃ Fin n`(여성 w의 위치), 여성 w마다 `womenRank w : Fin n ≃ Fin n`(남성 m의 위치). 즉 엄격하고 완전한 선호. 0이 1지망(관례 선언) | 일치 |
| `Profile.Stable P μ` | 완전매칭 μ(남성 m의 짝 = `μ m`, 여성 w의 짝 = `μ.symm w`)에 대해, 모든 (m,w)에서 "m이 w를 현재 짝보다 낮은 위치(더 선호)에 둠 **그리고** w가 m을 현재 짝보다 더 선호함"이 성립하지 않는다 = blocking pair 없음. `w = μ m`이면 `<`가 거짓이라 자동 통과 | 일치. 부등호 방향은 "위치 작음 = 선호"로 일관 |
| `Profile.stableMatchings P` | `Equiv.Perm (Fin n)`(모든 완전매칭) 중 `Stable`인 것의 유한집합(`classical`로 결정 가능성) | 일치 |
| T1 `exists_profile_with_48_stable_matchings` | 어떤 6×6 엄격 완전 선호 프로필에서 안정매칭이 48개 이상이다 | 일치. f(6) ≥ 48의 표준 진술. 원고 S8(DS_3, 48개)과 맞는다. 단 여성 순위는 원고에서 `7−R_ij`(1기반)이고 0기반으로 옮기면 `6−R_ij`이다(열이 라틴이라 일대일) |
| `antichain s` | s의 임의의 두 원소 x,y에 대해 x ≤ y이면 x = y (대칭이므로 서로 다른 두 원소는 비교 불가) | 일치. `IsAntichain (· ≤ ·)`와 동치 |
| `antichains V` | V의 모든 부분집합(Finset) 중 반사슬인 것. 빈 집합 포함 | 일치(docstring이 빈 반사슬 포함을 명시) |
| `totalNumberOfAntichains V` | 위 집합의 크기 | 일치 |
| `supportUnion supp Q` | Q에 속한 회전들의 남성 지지집합의 합집합 | 일치 |
| `OrderConvex Q` | x ≤ y ≤ z, x,z ∈ Q이면 y ∈ Q | 일치 |
| `TokenRun B W q` | q단계. 각 단계 지지집합 ≥ 2(`HMIN`), 지지 밖 참가자는 토큰 유지(`HOUT`), 지지 안 참가자는 `rank`가 엄격히 커지는 토큰으로 바뀜(`HWORSE`). 각 상태는 B ≃ W 일대일 | docstring이 "상태는 일대일"을 말하지 않음(지적 2) |
| `ConvexExecution supp` | 모든 볼록 Q에 대해, Q의 원소를 어떤 순서로 나열(`e`, 선형 확장 요구 없음)하고, 지지 합집합 위의 토큰 실행 T가 있어 i번째 단계의 지지가 `supp (e i)`와 같다 | "순서 요구 없음"을 docstring이 말하지 않음(지적 2) |
| T2 | R, M이 유한이고 R이 부분 순서집합, `card M ≤ 6`, 지지가 겹치면 비교 가능(HSHARE), HEXEC이면 R의 반사슬(빈 것 포함)은 48개 이하 | docstring 없음(지적 3). 모듈 docstring은 맞지만 Cor 2.4, 2.5, Prop 3.1을 빠뜨림 |

## 4. D. 공허성 점검

**가정 대응 (원고 행):**
- H6: 원고 Cor 2.4의 증명(313–322행)에서 `b = |B(R)| ≤ 6`, Prop 3.1에서 `N = 6`으로 쓰임.
- HSHARE: 원고 207–208행 "Rotations sharing an agent are comparable [KOGW Claim 4.6]". 원고는 남성 지지집합의 교집합만 쓰므로 남성 특수화이며 Lean의 `(supp ρ ∩ supp σ).Nonempty → 비교 가능`과 같다. ρ = σ인 경우는 `le_refl`로 자명.
- HEXEC: 원고 Lemma 2.1(216–243행) + Lemma 2.2 증명 261–272행(창 안에서 B(Q)의 남성이 같은 여성 집합 W에 일대일로 남음, 참가자는 엄격히 나빠짐, 비참가자 불변). 원고보다 약한 가정(지적 2)이다.
- 결론: 원고 Thm 4.8(≤ 48, 빈 반사슬 포함, 원고 461행)과 같은 수. 원고 |A(P)| = 16 + A_2 + A_3 (796행)의 16 = 1 + 15에 빈 반사슬이 포함됨.
- 숨은 가정 없음. 단 지적 2(d)의 |supp ρ| ≥ 2는 HEXEC에서 유도된다.

**손으로 만든 작은 예 (모두 H6, HSHARE, HEXEC를 만족):**
1. R = ∅ (M 임의, `Q.card = 0`): 볼록집합은 ∅뿐. `e : Fin 0 ≃ ∅`와 `q = 0`의 TokenRun(상태 1개, 공집합 위의 항등)이 존재. 반사슬 수 1 ≤ 48.
2. R = {ρ}, M = Fin 2, supp ρ = {a,b}: 볼록집합 ∅, {ρ}. {ρ}에서 B = {a,b}, q = 1, state 0 = id, state 1 = (a b). `rank x y := if y = x then 0 else 1`이면 두 남성 모두 0 < 1. HMIN은 |{a,b}| = 2. HSHARE는 자명. 반사슬 2(∅, {ρ}).
3. R = {ρ < σ}, M = Fin 3, supp ρ = {a,b}, supp σ = {b,c}: 지지가 b에서 겹쳐 비교 가능(OK). 볼록집합 ∅, {ρ}, {σ}, {ρ,σ}. Q = {ρ,σ}: e = (ρ, σ), state 0 = id, state 1 = a↔b 교환, state 2: b→c, c→a(b와 c가 현재 토큰 a, c를 순환). 남성 b의 토큰은 b → a → c이므로 `rank b b = 0, rank b a = 1, rank b c = 2`, 남성 a(0단계에만 참가): 토큰 a → b이므로 `rank a a = 0 < rank a b = 1`), 남성 c: c → a (`rank c c = 0 < rank c a = 1`). 모두 성립. 반사슬 3(∅, {ρ}, {σ}).
4. 음의 대조: 같은 지지 {a,b}를 가진 사슬 ρ < σ (M = Fin 2)는 HEXEC를 **만족하지 않는다**(두 번 엄격히 나빠지려면 토큰이 3개 필요). 이는 원고 Lemma 2.2의 b ≤ 2 ⟹ |Q| ≤ 1과 일치하여 HEXEC가 공허하지도 과도하게 약하지도 않음을 보여 준다.

**15원소 극값 사례 (원고 주장 + 직접 계산):**
- 원고는 Remark 5.4(956–965행)와 S8.1(1355–1365행)에서 DS_3의 회전 포셋 ≅ P_*(15원소, 반사슬 48개)라고 쓴다. 이 포셋이 Lean 가정 H6·HSHARE·HEXEC를 만족한다고 **문장으로 명시하지는 않는다**. Lemma 2.1/2.2에 의해 실제 회전은 가정을 만족하므로 함의되지만 서술은 없다.
- 확인을 위해 원고 S8의 행렬 R로 직접 계산했다(임시 스크립트, 보존되지 않았다. a temporary script that was not preserved; an independent re-check is auxiliary/check_ds3_hypotheses.py). 결과: 안정매칭 48개(Lean의 `Stable` 정의 그대로 센 것), 하위 원소(join-irreducible) 15개, 각 지지 크기 2, HSHARE 성립, 반사슬 48개, 볼록 부분집합 814개 모두에서 선형 확장 순서로 실행하면 각 단계의 지지가 회전의 지지와 같고 참가자가 엄격히 나빠지며 비참가자가 불변(HEXEC의 실행이 존재). 즉 DS_3은 가정을 모두 만족하면서 결론의 상한 48을 정확히 달성한다. 가정은 공허하지 않고 결론도 사소하지 않다.
- 위 계산은 제 스크립트의 결과이며 Lean 증명이나 원고 인증서와 독립이다. 원고 S9의 체커(`check_ds3_pstar.py`)를 돌리지는 않았다.

## 5. [미확인] 목록

- Challenge.lean이 Lean에서 실제로 컴파일되는지(`public import`, `module` 문법, `@[expose] public section`, 본문의 `DecidableEq M`이 `Classical.propDecidable`에서 오는 점)는 직접 돌려 보지 않았다. 제 검토는 읽기만이다.
- Solution이 이 진술을 정말 증명하는지(Comparator 통과)는 범위 밖이다.
- `lean/`·원고 외의 DS_3 데이터 원문(Benjamin–Converse–Krieger 1995 Fig. 1)과 S8 행렬의 일치는 확인하지 않았다. 원고가 쓴 행렬을 그대로 입력했다. 행렬이 라틴 방진이고 48개를 낸다는 것만 확인했다.
- 원고의 번호(Lemma 2.1, Theorem 3.2, Theorem 4.8 등)는 `STATEMENT_INVENTORY_KO.md`와 섹션 순서로 추정했다. 컴파일된 PDF의 번호와 대조하지 않았다.
- Palomar 규칙 문서 245–262행은 읽었으나, 전체 규칙(262행 이후 모듈 이름 규칙 등)은 읽지 않았다.
- `OrderConvex`와 Mathlib `Set.OrdConnected`의 정확한 대응, `antichain`과 `IsAntichain`의 동치는 수학적으로 확인했고 Lean으로 확인하지는 않았다.

시작 2026-12-10 21:16:49 KST, 끝 2026-12-10 21:19:32 KST (둘 다 `date`로 읽음).
