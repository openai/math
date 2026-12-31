module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Spool
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Delivery

/-!
# From networks to geometric extraction

Assemble the arithmetic inputs and the engine, assuming realizability.
The mixed rank outcome also uses a supplementary rank mechanism (`RankWin`).

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

namespace Mix

structure Case (perm : Permit) (S : Spindle) (u : Finset S.ι) (k h C n : ℕ) where
  t : ℕ
  s : ℕ
  ht : t ≤ C * n
  hs : s ≤ C * n
  a : Board
  b : Board
  link : Link a b
  ok : perm n link
  F : Calls a S.ι (Mix S.K S.L t s)
  good : Good S.c S.d u S.v n k h F

variable {perm : Permit} {S : Spindle} {u : Finset S.ι} {k h C n : ℕ}

def Issue (J : Type) (δ : ℝ) (x : Case perm S u k h C n) : Prop :=
  ∃ f : Family x.a J, ¬ Secret S.c S.d x.F f (δ * n)

def IssueRank (A B J : Type) [Fintype A] [Fintype B] (m : ℕ)
    (x : Case perm S u k h C n) : Prop :=
  n ≤ C * x.t ∧
    S.c.base ^ x.t ≤ C * S.d.base ^ x.s ∧
    S.d.base ^ x.s ≤ C * S.c.base ^ x.t ∧
    ∃ _ : RankRequest S.c S.d u S.v n k m x.F A B J, Fintype.card B < Fintype.card A

section

variable {d : Dial} (x : ∀ j, Case perm S u k h C (d.n j))
variable (hd : Digit d (fun j => reel u (x j).t (x j).s))

abbrev seq : ReelSeq S d :=
  ⟨u, _, _, C, fun j => (x j).ht, fun j => (x j).hs, hd⟩

abbrev prog : Program (seq x hd).tape (fun j => (x j).a) :=
  ⟨k, h, fun j => (x j).F, fun j => (x j).good⟩

variable (realize : Realization perm) (win : SmallWin)
include hd realize win

lemma reach :
    ∃ (T : Tube.{0}) (X : Late T (seq x hd).tape.pad (fun j => (x j).a)),
      X.Matched ∧ ∃ z i ρ, (prog x hd).Won X z i ρ := by
  obtain ⟨G, ⟨Y⟩⟩ := realize.small (fun j => (x j).link) (fun j => (x j).ok)
    (seq x hd).growth
  exact ⟨_, _, Y.final, win (seq x hd).small Y (prog x hd)⟩

lemma issue {J : Type} [Fintype J] {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ j, Issue J δ (x j)) : False := by
  choose f hf using h
  obtain ⟨T, X, hX, z, i, ρ, hz⟩ := reach x hd realize win
  obtain ⟨j, o, ho⟩ := winVisibility (seq x hd).small hX hz f δ hδ
  rw [show _ = _ from Set.ext ((prog x hd).mem_payload f j o)] at ho
  exact hf j ⟨o, ho⟩

lemma rank (hr : RankWin)
    {A B J : Type} [Fintype A] [Fintype B] [Fintype J] {m : ℕ} (hm : 0 < m)
    (h : ∀ j, IssueRank A B J m (x j)) : False := by
  choose f hf using fun j => (h j).2.2.2
  obtain ⟨T, X, hX, z, i, ρ, hz⟩ := reach x hd realize win
  have hb : Balanced (seq x hd) := ⟨fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2.1⟩
  exact (hf 0).not_ge (hr _ hb _ hX hz hm f)

end

lemma contradiction (pages : TwoChainPages) {P : ℕ → Prop}
    (issue : ∀ n, Case perm S u k h C n → Prop)
    (bad : ∀ n, ¬ P n → ∃ x, issue n x)
    (never : ∀ (d : Dial) (x : ∀ j, Case perm S u k h C (d.n j)), Digit d (fun j => reel u (x j).t (x j).s) →
      (∀ j, issue (d.n j) (x j)) → False) :
    ∀ᶠ n in Filter.atTop, P n := by
  let e n (x : Subtype (issue n)) := reel u x.val.t x.val.s
  exact subsequence pages _ (fun n h => (bad n h).elim fun x hx => ⟨⟨x, hx⟩⟩) e e
    (fun d x hd _ => never d _ hd (fun j => (x j).property))

public theorem extraction (pages : TwoChainPages) (realize : Realization perm)
    (win : SmallWin) : MixExtraction perm := by
  intro K _ _ _ L _ _ _ E _ _ c g ι _ _ u v k h C J _ δ hδ
  let := Fintype.ofFinite J
  apply contradiction (perm := perm) (S := spindle c g v) (u := u)
    (k := k) (h := h) (C := C) pages (fun _ => Issue J δ)
  · intro n hp
    push Not at hp
    obtain ⟨t, s, ht, hs, a, b, l, ok, F, good, f, hf⟩ := hp
    exact ⟨⟨t, s, ht, hs, a, b, l, ok, F, good⟩, f, hf⟩
  · exact fun _ x hd => issue x hd realize win hδ

public theorem mixRank (pages : TwoChainPages) (realize : Realization perm)
    (win : SmallWin) (hr : RankWin) : MixRank perm := by
  intro K _ _ _ L _ _ _ E _ _ c g ι _ _ u v k h C A B J _ _ _ m hm
  let := Fintype.ofFinite J
  apply contradiction (perm := perm) (S := spindle c g v) (u := u)
    (k := k) (h := h) (C := C) pages (fun _ => IssueRank A B J m)
  · intro n hp
    push Not at hp
    obtain ⟨t, s, ht, hs, ht', hl, hr, a, b, l, ok, F, good, h⟩ := hp
    exact ⟨⟨t, s, ht, hs, a, b, l, ok, F, good⟩, ht', hl, hr, h⟩
  · exact fun _ x hd => rank x hd realize win hr hm

end Mix

section

variable {d : Dial} {S : Spindle} {t u : Tape S d} {a b : Run} {link : Cord a b}
variable {r : Reduction u.pad t.pad} {p : Program t a} {q : Program u b}

lemma lock
    (pref : r.pullK ⊥ = u.pref) (inner : r.pullK t.inner = u.base)
    (base : r.pullK t.base = u.reserve)
    (low : ∀ i, ∃ f, link.Low (q.low i) (p.low i) f ∧
      ∀ j w (m : Model u.paper j),
      coneAdd (m.book ((u j).lo.erase (d.κ j) (q.col i j w)).negPoint)
        (m.book ((u j).hi.pre (d.κ j) S.ι).point) =
      m.book ((r.equip j).pre ((t j).lo.erase (d.κ j) (p.col i j (f j w)))).point) :
    Interlocks link r p q where
  pref := pref
  fee _ := Fee.mk.injEq .. |>.mpr ⟨inner, base, rfl⟩
  low := low

lemma post {J J' : Type} [Fintype J'] (f : Request a J) (f' : Request b J')
    (row : t.Rows f.tag) {radius : ℕ → ℝ} (nonneg : 0 ≤ radius)
    (inner : r.pullK t.inner = u.base)
    (active : ∀ j i, (t j).Active (row j i))
    (g : Route f'.tag f.tag) (hg : link.Late f'.base f.base g)
    (lifts : ∀ j o w, w ∈ (q.calls j).feasible (u j).red (f' j) o →
      InBox (t j).red (radius j) (row j (g j o) ⬝ᵥ r.map j w)) :
    Posts link r q f f' (t.crate row radius) := by
  refine ⟨t.soft_crate row nonneg, .crate active nonneg, g, hg, fun j o w hw => ?_⟩
  refine ⟨(t.mem_crate row nonneg ..).mpr
    (lifts j o w ((q.mem_payload f' j o w).mp hw.1)), ?_⟩
  change w ∈ r.pullK t.inner j
  rw [inner]
  exact u.inner_base j hw.2

end

namespace Two

open ArithmeticGeometry.Langlands

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {ι : Type} [Fintype ι] [Nonempty ι]

structure Bad (perm : Permit) (c : Codec E K) (v : Finset ι) (k h C : ℕ)
    (J J' : Type) (δ : ℝ) (n : ℕ) where
  t : ℕ
  s : ℕ
  l : ℕ
  ht : t ≤ s
  hs : s ≤ l
  sb : s ≤ C * n
  lb : l ≤ C * 2 ^ n
  a : Board
  b : Board
  link : Link a b
  ok : perm n link
  F : Calls a ι (Word K s)
  G : Calls b ι (Word K l)
  good : Good c v ht hs n k h link F G
  fam : Family a J
  fam' : Family b J'
  ret : Return c v hs link G fam fam'
  bad (o) : ¬ Visible (Word.reduce ht).toRingHom (δ * n)
      {x ∈ F.feasible (c.red s) fam o | InBox (c.red s) ret.r (ret.row o ⬝ᵥ x)}

variable {perm : Permit} {c : Codec E K} {v : Finset ι} {k h C : ℕ} {J J' : Type} {δ : ℝ}

namespace Bad

variable {n : ℕ} (x : Bad perm c v k h C J J' δ n)

abbrev small := reel c v le_rfl x.ht
abbrev large := reel c v x.ht x.hs

lemma mask_passive (w : x.large.W) :
    x.large.pref (x.large.passive w) = x.small.passive (x.large.pref w) := by
  change x.large.pref (mask v * w) = mask v * _
  have hw : x.large.pref (mask v) = mask v := funext (map_mask x.large.hi.top v)
  rw [map_mul, hw]

end Bad

structure Series (perm : Permit) (c : Codec E K) (v : Finset ι) (k h C : ℕ)
    (J J' : Type) (δ : ℝ) (d : Dial) where
  x : ∀ j, Bad perm c v k h C J J' δ (d.n j)
  small : Digit d (fun j => (x j).small)
  large : Digit d (fun j => (x j).large)

namespace Series

variable {d : Dial} (z : Series perm c v k h C J J' δ d)

abbrev a : Run := fun j => (z.x j).a
abbrev b : Run := fun j => (z.x j).b
abbrev link : Cord z.a z.b := fun j => (z.x j).link

abbrev t := tape c v le_rfl (fun j => (z.x j).ht) z.small
  (C := C) (fun j => (z.x j).ht.trans (z.x j).sb)
abbrev u := tape c v (fun j => (z.x j).ht) (fun j => (z.x j).hs) z.large
  (C := C) (fun j => (z.x j).sb)

abbrev r : Reduction z.u.pad z.t.pad where
  map j := (z.u j).pref.toAddMonoidHom
  surj j := applyEach_surjective ι (f := (z.u j).hi.top)
    (Word.reduce_surjective (z.x j).hs)
  atIndex _ := Equiv.refl _
  unit := rfl

abbrev p : Program z.t z.a :=
  ⟨k, h, fun j => (z.x j).F, fun j => (z.x j).good.small⟩
abbrev q : Program z.u z.b :=
  ⟨k, h, fun j => (z.x j).G, fun j => (z.x j).good.large⟩

lemma passive (j w) :
    (z.t j).passive (z.r.map j w) = (z.u j).pref ((z.u j).passive w) :=
  ((z.x j).mask_passive w).symm

lemma pull_inner : z.r.pullK z.t.inner = z.u.base := by
  funext j
  ext w
  change (z.t j).passive (z.r.map j w) = 0 ↔ _
  rw [z.passive]
  rfl

lemma pull_base : z.r.pullK z.t.base = z.u.reserve := by
  funext j
  ext w
  change (z.t j).pref ((z.t j).passive (z.r.map j w)) = 0 ↔
    (z.u j).short ((z.u j).passive w) = 0
  rw [z.passive, Reel.short_eq]
  rfl

lemma interlocks : Interlocks z.link z.r z.p z.q := by
  refine lock ?_ z.pull_inner z.pull_base ?_
  · funext j
    ext w
    change z.r.map j w ∈ (⊥ : AddSubgroup _) ↔ _
    exact AddSubgroup.mem_bot
  · intro i
    choose f hf hc using fun j => (z.x j).good.compatible i
    refine ⟨f, hf, fun j w m => ?_⟩
    have compat : (z.u j).hi.top ∘ z.q.col i j w = z.p.col i j (f j w) := hc j w
    have ht := (z.u j).lo.erase_add_deeper (c := z.q.col i j w) m.book (z.u j).hi (z.t j).lo
      (z.u j).chain (fun x => c.reduce_red (z.x j).hs (c.τ x))
      ((z.q.ok j).low.primitive i w)
    rw [compat] at ht
    exact ht

abbrev f : Request z.a J := fun j => (z.x j).fam
abbrev f' : Request z.b J' := fun j => (z.x j).fam'
abbrev row : z.t.Rows z.f.tag := fun j => (z.x j).ret.row
abbrev radius (j) := (z.x j).ret.r
abbrev A := z.t.crate z.row z.radius

lemma nonneg : 0 ≤ z.radius := fun j => (z.x j).ret.nonneg

lemma posts [Fintype J'] : Posts z.link z.r z.q z.f z.f' z.A :=
  post z.f z.f' z.row z.nonneg z.pull_inner
    (fun j => (z.x j).ret.active) (fun j => (z.x j).ret.map)
    (fun j => (z.x j).ret.matched) (fun j => (z.x j).ret.lifts)

lemma secret [Fintype J] [Fintype J'] (realize : Realization perm)
    (win : ReturnEngine) : z.t.Reveals (z.p.payload z.f ⊓ z.A) := by
  have gt : Growth z.t.pad d.n := growth _ _ _ _ _ _ (fun j => (z.x j).sb)
  have gu : Growth z.u.pad (fun j => 2 ^ d.n j) := growth _ _ _ _ _ _ (fun j => (z.x j).lb)
  obtain ⟨_, _, _, h⟩ := realize z.link (fun j => (z.x j).ok) gt gu z.r
  have sm : SmallScale z.t := ⟨fun _ => rfl, gt.modest⟩
  exact win (f := z.f) (f' := z.f') sm h z.interlocks z.posts

include z in
lemma false [Fintype J] [Fintype J'] (realize : Realization perm)
    (win : ReturnEngine) (hδ : 0 < δ) : False := by
  obtain ⟨j, o, ho⟩ := z.secret realize win δ hδ
  have e : ((z.p.payload z.f ⊓ z.A) j o : Set _) =
      {x ∈ (z.p.calls j).feasible (z.t j).red (z.f j) o |
        InBox (z.t j).red (z.radius j) (z.row j o ⬝ᵥ x)} :=
    Set.ext fun _ => and_congr (z.p.mem_payload ..) (z.t.mem_crate z.row z.nonneg ..)
  rw [e] at ho
  exact (z.x j).bad o ho

end Series

public theorem extraction (pages : TwoChainPages) (realize : Realization perm)
    (win : ReturnEngine) : TwoExtraction perm := by
  intro K _ _ _ E _ _ c ι _ _ v k h C J J' _ _ δ hδ
  let := Fintype.ofFinite J
  let := Fintype.ofFinite J'
  apply subsequence pages (Bad perm c v k h C J J' δ) _
    (fun _ => Bad.small) (fun _ => Bad.large)
  · exact fun _ x hd hf => Series.false ⟨x, hd, hf⟩ realize win hδ
  · intro n hp
    push Not at hp
    obtain ⟨t, s, l, ht, hs, sb, lb, a, b, link, ok, F, G, good, f, f', ret, h⟩ := hp
    exact ⟨⟨t, s, l, ht, hs, sb, lb, a, b, link, ok, F, G, good, f, f', ret, h⟩⟩

end Two

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
