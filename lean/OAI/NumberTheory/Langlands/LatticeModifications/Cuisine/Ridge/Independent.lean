module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Latch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Independence of ridge choices

Insert a bridge ridge whose inventory is fresh for both choices, with Note
fresh for both Notes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}
variable {s : Station I} {φ : Flight M n} {m : I → Marker} {a : Batch M.N}
variable {x w : Qty} {y : I → Qty} {c : ℝ}
variable [Serre.Available.{0}]
variable {v : Viewer M} {Z : Type} {r : Recipe s.U v.lamp Z} {d : Note φ}
variable {vol : Qty → ℝ} {lo hi : Qty → Prop} {allow : Permit M}
variable {k : ℕ} {ψ : Flight M k} {g : Note ψ} {w' : Qty}
variable {r₁ r₂ : Region M}

structure Plant (s : Station I) (v : Viewer M) (hi : Qty → Prop)
    (allow : Permit M) (r : Recipe s.U v.lamp Z) (vol : Qty → ℝ) : Prop where
  worth : Worthy s v.lamp vol
  send : Sends s hi r
  rule : Rule s v hi hi allow r
  issues : Issues s hi allow

structure Boost (s : Station I) (hi : Qty → Prop) (allow : Permit M)
    (x w : Qty) {φ : Flight M n} (d : Note φ) : Prop where
  valid : φ.Valid s w
  allow : allow w φ
  up : hi (x+w)
  withdraw : Withdraws s.U d

omit [Serre.Available] in
lemma Issues.boost (issue : Issues s hi allow) (hx : s.F.White x)
    (h : φ.Valid s w) (ok : allow w φ) (high : hi w) (wd : Withdraws s.U d) :
    Boost s hi allow x w d where
  valid := h
  allow := ok
  up := add_comm w x ▸ issue.mono high hx.supports hx.nonneg
  withdraw := wd

namespace Plant

variable (p : Plant s v hi allow r vol)
include p

/-- Tap by the second ridge under the latch of the first ridge.
At target width (high), that latch is known. -/
lemma compare_le (ha : Swell M s x a y m c)
    (b : Boost s hi allow x w d) (fa : Fits s φ m a) (hd : d.Uses s.U r₁)
    (b' : Boost s hi allow x w' g) (fa' : Fits s ψ m a) (hg : g.Uses s.U r₂)
    (fresh : apartFrom s φ.all ψ.all) (dis : ∀ᶠ i in s.U.f, Disjoint (r₁ i) (r₂ i)) (z : Z) :
    latch v r x w d a z ≤ latch v r x w' g a z := by
  refine le_screen.mpr fun e => ?_
  have higher := p.issues.mono b'.up b.valid.setup.approaches.supports b.valid.setup.nonneg
  have hb := swell_exit b'.valid ha fa' e
  have fit := fits_stepped b'.valid ha fa (fresh.mono fun _ h => h.symm) e.1
  rw [← latch_eq p.worth p.send p.rule b'.up hb b.valid b.allow higher fit b.withdraw]
  have inc (y : Qty) : y ≤ y + w' := fun i => le_add_of_nonneg_right (b'.valid.setup.nonneg i)
  exact latch_sends p.worth p.send b.valid b.up ha fa higher hb fit
    (inc x) (.of_forall fun i => inc (y i)) (uses_tap b'.valid hg v a e) hd
    (dis.mono fun _ h => h.symm) z

lemma compare_eq (ha : Swell M s x a y m c)
    (b : Boost s hi allow x w d) (fa : Fits s φ m a) (hd : d.Uses s.U r₁)
    (b' : Boost s hi allow x w' g) (fa' : Fits s ψ m a) (hg : g.Uses s.U r₂)
    (fresh : apartFrom s φ.all ψ.all) (dis : ∀ᶠ i in s.U.f, Disjoint (r₁ i) (r₂ i)) (z : Z) :
    latch v r x w d a z = latch v r x w' g a z := by
  exact le_antisymm (p.compare_le ha b fa hd b' fa' hg fresh dis z)
    (p.compare_le ha b' fa' hg b fa hd (fresh.mono fun _ h => h.symm)
      (dis.mono fun _ h => h.symm) z)

end Plant

section fresh
omit [Serre.Available]

lemma tiny (U : UFrame I) (v : Viewer M) {a b} (f : Tape M a b) :
    ∃ r, ThinZone U r ∧ f.Uses U r := by
  obtain ⟨r, hr, h⟩ := MX.tiny (U := U) f.mx
  refine ⟨r, .of_forall hr, ?_⟩
  simpa using Tape.uses_cut h v.mask

lemma thin_sup {U : UFrame I} (t : ThinZone U r₁) (t' : ThinZone U r₂) :
    ThinZone U (fun i => r₁ i ⊔ r₂ i) :=
  (t.and t').mono fun _ h => h.1.sup h.2

lemma split_fresh {A B C}
    (h : apartFrom s (fun i => A i ∪ B i) C) :
    apartFrom s A C ∧ apartFrom s B C :=
  ⟨h.mono fun _ i => (Finset.disjoint_union_left.mp i).1,
    h.mono fun _ i => (Finset.disjoint_union_left.mp i).2⟩

lemma Issues.lucky (issue : Issues s hi allow)
    (A) (sA : RoleSpare s.U A) {r : Region M} (t : ThinZone s.U r) :
    ∃ w n, ∃ (φ : Flight M n) (d : Note φ), Soon s φ ∧ IsSteps s.U φ ∧ apartFrom s A φ.all ∧
      d.Uses s.U (fun i => (r i)ᶜ) ∧ ∀ x, s.F.White x → Boost s hi allow x w d := by
  obtain ⟨_, _, _, h, o, u, e, st, f⟩ := issue.flight A sA
  obtain ⟨_, w, d⟩ := withdraw_fresh h t
  exact ⟨_, _, _, _, e, st, f, d, fun _ x => issue.boost x h o u w⟩

end fresh

lemma nonzero (worth : Worthy s v.lamp vol) (ha : Swell M s x a y m c)
    (nz : aid (meal s.U v.lamp a) ≠ 0) : c ≠ 0 :=
  fun e => nz (len_faithful _ _ (by rw [worth.price ha, e, zero_mul]))

omit [Serre.Available] in
lemma bot_of_zero {C : Ac} [Abel C] {X : C} (h : aid X = 0) (K : Sb X) : K = ⊥ := by
  rw [← Mor.aid_push K, h, Mor.zero_push]

lemma Plant.independent (p : Plant s v hi allow r vol)
    (ha : Swell M s x a y m c) (b : Boost s hi allow x w d) (fa : Fits s φ m a)
    {y' m' c'} (ha' : Swell M s x a y' m' c') (b' : Boost s hi allow x w' g)
    (fa' : Fits s ψ m' a) (z) :
    latch v r x w d a z = latch v r x w' g a z := by
  by_cases nz : aid (meal s.U v.lamp a) = 0
  · exact (bot_of_zero nz _).trans (bot_of_zero nz _).symm
  obtain ⟨_, t, hd⟩ := tiny s.U v d
  obtain ⟨_, t', hg⟩ := tiny s.U v g
  obtain ⟨_, _, _, _, e, _, f, u, boost⟩ := p.issues.lucky _ ((spare ha).union
    (b.valid.setup.usage.spare.roleSpare.union b'.valid.setup.usage.spare.roleSpare)) (thin_sup t t')
  obtain ⟨fr, f⟩ := split_fresh f
  obtain ⟨f₁, f₂⟩ := split_fresh f
  specialize boost x ha.white
  exact (p.compare_eq ha b fa hd boost
      (e.fits p.issues.inhabited ha (nonzero p.worth ha nz) fr) u f₁
      (.of_forall fun _ => disjoint_compl_right.mono_left le_sup_left) z).trans
    (p.compare_eq ha' b' fa' hg boost
      (e.fits p.issues.inhabited ha' (nonzero p.worth ha' nz) fr) u f₂
      (.of_forall fun _ => disjoint_compl_right.mono_left le_sup_right) z).symm

namespace Plant

variable (p : Plant s v hi allow r vol)

/-- Canonical extension to all white widths, not necessarily earning without
further movement data. -/
def stretch (_p : Plant s v hi allow r vol) : Recipe s.U v.lamp Z where
  k x a z := Classical.epsilon fun K =>
    ∃ y m c w n, ∃ (φ : Flight M n) (d : Note φ),
      Swell M s x a y m c ∧ Boost s hi allow x w d ∧ Fits s φ m a ∧
      K = latch v r x w d a z

omit [Serre.Available] in
private lemma eps {X : Type*} [Nonempty X] {P : X → Prop} {x : X}
    (hx : P x) (u : ∀ y, P y → y = x) : Classical.epsilon P = x :=
  u _ (Classical.epsilon_spec ⟨_, hx⟩)

lemma stretch_eq (ha : Swell M s x a y m c) (b : Boost s hi allow x w d)
    (fa : Fits s φ m a) (z) :
    p.stretch.k x a z = latch v r x w d a z := by
  refine eps ⟨_, _, _, _, _, _, _, ha, b, fa, rfl⟩ ?_
  rintro _ ⟨_, _, _, _, _, _, _, ha', b', fa', e⟩
  exact e.trans (p.independent ha' b' fa' ha b fa z)

lemma stretch_high (hx : hi x) (ha : Swell M s x a y m c) (z) :
    p.stretch.k x a z = r.k x a z := by
  by_cases nz : aid (meal s.U v.lamp a) = 0
  · exact (bot_of_zero nz _).trans (bot_of_zero nz _).symm
  obtain ⟨_, _, _, h, ok, up, e, _, f⟩ := p.issues.flight _ (spare ha)
  have fa := e.fits p.issues.inhabited ha (nonzero p.worth ha nz) f
  obtain ⟨_, wd⟩ := exists_note h
  have b := p.issues.boost ha.white h ok up wd
  exact (p.stretch_eq ha b fa z).trans (latch_eq p.worth p.send p.rule hx ha h ok b.up fa wd z)

lemma stretch_sends : Sends s s.F.White p.stretch := by
  intro x a y m c x' b y' m' c' _ ha _ hb xx yy f z
  by_cases nz : aid (meal s.U v.lamp a) = 0
  · rw [bot_of_zero nz (p.stretch.k x a z), Mor.push_bot]; exact bot_le
  by_cases nz' : aid (meal s.U v.lamp b) = 0
  · exact le_trans (bot_of_zero nz' _).le bot_le
  obtain ⟨_, t, hf⟩ := tiny s.U v f
  obtain ⟨_, _, _, _, e, _, fr, u, boost⟩ := p.issues.lucky _ ((spare ha).union (spare hb)) t
  have fa := e.fits p.issues.inhabited ha (nonzero p.worth ha nz) (split_fresh fr).1
  have fb := e.fits p.issues.inhabited hb (nonzero p.worth hb nz') (split_fresh fr).2
  have b₁ := boost x ha.white
  have b₂ := boost x' hb.white
  rw [p.stretch_eq ha b₁ fa, p.stretch_eq hb b₂ fb]
  exact latch_sends p.worth p.send b₁.valid b₁.up ha fa b₂.up hb fb xx yy hf u
    (.of_forall fun _ => disjoint_compl_right) z

lemma stretch_rule : Rule s v s.F.White hi allow p.stretch := by
  intro x a y m c hx ha w n φ h ok up fa z
  obtain ⟨d, wd⟩ := exists_note h
  have b : Boost s hi allow x w d := ⟨h, ok, up, wd⟩
  have eq := Sends.withdraws p.stretch_sends p.worth hx ha (swell_bottom h ha fa) (wd.enter a) z
  rw [← eq, p.stretch_eq ha b fa, push_latch p.worth ha h fa wd]
  exact congrArg _ (funext (fun e => (p.stretch_high up (swell_exit h ha fa e) z).symm))

end Plant

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
