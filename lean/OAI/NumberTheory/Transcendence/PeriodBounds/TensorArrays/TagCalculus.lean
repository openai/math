/-
Builds on and adapts OAI.NumberTheory.Transcendence.Schanuel.Presentation, in particular Core,
Ops and TensorBound. Compare also OAI.NumberTheory.Transcendence.Schanuel.ModeTests (e.g.,
Trace) for related row calculus; and Groups.RSys.BlockMap
(similar block math; adapting some code, here handling also the
case without a given fintype on rows).
See project and cited sources for further credits, here too.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Radius

/-!
# Tag and variable calculus

For *Arithmetic estimates* B etc.; see TensorArrays.Basic. We show closure for
stacks of variables with arbitrary surjective readout, keeping the
tagged realizations exact. As a consequence, "carded" generators
are realizable by genuine collections of Q variables (with
controlled complexity).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix
open scoped Classical Kronecker

variable {X Y I J : Type} {K : Subfield ℂ}

lemma Wire.prod [Fintype X] [Fintype Y] {g : Gen X} {h : Gen Y}
    (hg : Wire g) (hh : Wire h) : Wire (g.prod h) := by
  rcases hg with ⟨_,net,rfl⟩; rcases hh with ⟨_,net',rfl⟩
  rw [Gen.pulse_prod]
  exact .pulse _

lemma Wire.wire [Fintype X] [Nonempty X] (y : ℝ) : Wire (Gen.wire y X) := by
  rw [Gen.wire_pulse]
  exact .pulse _

namespace Stamp

@[implicit_reducible]
def solo (m : PortLayout) : Stamp (fun _ : Unit => m) where
  portLayout := m
  ink _ := id
  loc _ := Tensor.Layout.local_id _
  inj := by
    rintro ⟨⟨⟩,p⟩ ⟨⟨⟩,q⟩ (h : p = q)
    cases h; rfl

@[implicit_reducible]
def nest {J : I → Type} {m : ∀ i, J i → PortLayout}
    (s : ∀ i, Stamp (m i)) (t : Stamp (fun i => (s i).portLayout)) :
    Stamp (fun z : Sigma J => m z.1 z.2) where
  portLayout := t.portLayout
  ink z := t.ink z.1 ∘ (s z.1).ink z.2
  loc z := (t.loc z.1).comp ((s z.1).loc z.2)
  inj := by
    rintro ⟨⟨i,j⟩,p⟩ ⟨⟨k,l⟩,q⟩ h
    have : i = k := t.sector h
    subst k
    have h' : (s i).ink j p = (s i).ink l q := t.injective i h
    have : j = l := (s i).sector h'
    subst l
    cases (s i).injective j h'
    rfl

@[implicit_reducible]
def prod {m : I → PortLayout} {n : J → PortLayout} (s : Stamp m) (t : Stamp n) :
    Stamp (fun z : I × J => (m z.1).prod (n z.2)) where
  portLayout := s.portLayout.prod t.portLayout
  ink z p := (s.ink z.1 p.1, t.ink z.2 p.2)
  loc z := by intro y x w h; exact ⟨s.loc _ y h.1, t.loc _ y h.2⟩
  inj := by
    rintro ⟨⟨i,j⟩,p,q⟩ ⟨⟨k,l⟩,r,u⟩ h
    have a : s.ink i p = s.ink k r := congrArg Prod.fst h
    have b : t.ink j q = t.ink l u := congrArg Prod.snd h
    cases s.sector a; cases t.sector b
    cases s.injective i a; cases t.injective j b
    rfl

end Stamp

namespace Clay

lemma gen_eq {m : PortLayout} {a b : Matrix X m.port ℂ} {ha : Surj a} {hb : Surj b}
    (h : a = b) : (⟨m,a,ha⟩ : Gen X) = ⟨m,b,hb⟩ := by
  cases h
  rfl

lemma surj_recols {Z : Type} [Fintype Y] [Fintype Z] {a : Matrix X Y ℂ}
    (ha : Surj a) (e : Z ≃ Y) : Surj (a.submatrix id e) := by
  intro u
  obtain ⟨v,rfl⟩ := ha u
  exact ⟨v ∘ e, by rw [submatrix_mulVec_equiv]; simp [Function.comp_assoc]⟩

lemma size_nonneg (c : Clay) : 0 ≤ c.size := Nat.cast_nonneg _

/-- Read a collection of variables after applying some independent rows. -/
@[implicit_reducible]
def panel (c : Clay) (s : c.Ink) (A : Matrix X c.Var ℂ) (ha : Surj A) : Gen X :=
  (s.stack c.g).push A ha

lemma panel_mul (c : Clay) (s : c.Ink) [Fintype X] (A : Matrix X c.Var ℂ) (ha : Surj A)
    (B : Matrix Y X ℂ) (hb : Surj B) :
    c.panel s (B * A) (hb.mul ha) = (c.panel s A ha).push B hb :=
  gen_eq (Matrix.mul_assoc ..)

lemma panel_rows (c : Clay) (s : c.Ink) (A : Matrix X c.Var ℂ) (ha : Surj A)
    (f : Y → X) (hf : Function.Injective f) :
    c.panel s (A.submatrix f id) (ha.rows hf) = (c.panel s A ha).rows f hf := rfl

lemma panel_one (c : Clay) [DecidableEq c.Var] (s : c.Ink) :
    c.panel s 1 Surj.one = s.stack c.g :=
  gen_eq (Matrix.one_mul _)

private lemma wire_column [Fintype X] {g : Gen X} (h : Wire g) (x : X) :
    ∃ p, ∀ y, g.mat y p = if y = x then 1 else 0 := by
  rcases h with ⟨_,net,rfl⟩
  refine ⟨x, fun y => ?_⟩
  exact Matrix.one_apply

lemma Thin.column {c : Clay} [DecidableEq c.Var] (h : c.Thin) (s : c.Ink) (x : c.Var) :
    ∃ p, ∀ y, (s.stack c.g).mat y p = if y = x then 1 else 0 := by
  rcases x with ⟨i,x⟩
  obtain ⟨p,hp⟩ := wire_column (h i) x
  refine ⟨s.ink i p, ?_⟩
  rintro ⟨j,y⟩
  by_cases e : j = i
  · subst j; rw [s.stack_ink, hp]; simp
  rw [s.stack_zero]; simp [e]
  rintro ⟨q,hq⟩; exact e (s.sector hq)

lemma Thin.coeffs {c : Clay} (h : c.Thin) (s : c.Ink)
    (A : Matrix X c.Var ℂ) (ha : Surj A)
    (hm : InMat K (c.panel s A ha).mat) : InMat K A := by
  intro x i
  obtain ⟨p,hp⟩ := h.column s i
  have : (∑ j, A x j * (s.stack c.g).mat j p) ∈ K := hm x p
  simpa [hp] using this

/-! ### A single variable -/

section

variable [Fintype Y] (g : Gen Y)

@[implicit_reducible]
def once : Clay where
  I := Unit
  V _ := Y
  g _ := g

def onceE : (once g).Var ≃ Y :=
  (Equiv.sigmaEquivProd Unit Y).trans (Equiv.punitProd Y)

lemma once_number : (once g).number = 1 := Fintype.card_unit

lemma once_size : (once g).size = Fintype.card Y :=
  congrArg Nat.cast (Fintype.card_congr (onceE g))

abbrev solo : (once g).Ink := Stamp.solo g.portLayout

lemma once_stack :
    ((solo g).stack (once g).g).mat = g.mat.submatrix (onceE g) id := by
  ext ⟨i,x⟩ p; exact (solo g).stack_ink (once g).g i x p

lemma once_panel (A : Matrix X Y ℂ) (ha : Surj A) :
    (once g).panel (solo g) (A.submatrix id (onceE g)) (surj_recols ha _) = g.push A ha := by
  apply gen_eq
  rw [once_stack, submatrix_mul_equiv]
  rfl

/-- Solo readout matrix, no transformation. -/
def eye [DecidableEq Y] : Matrix Y (once g).Var ℂ :=
  (1 : Matrix Y Y ℂ).submatrix id (onceE g)

lemma eye_surj [DecidableEq Y] : Surj (eye g) := surj_recols Surj.one _

lemma eye_over [DecidableEq Y] : InMat K (eye g) := InMat.one.submatrix _ _

lemma eye_panel [DecidableEq Y] :
    (once g).panel (solo g) (eye g) (eye_surj g) = g :=
  (once_panel g 1 Surj.one).trans (gen_eq (Matrix.one_mul g.mat))

lemma eye_mulVec [DecidableEq Y] (v) : eye g *ᵥ v = v ∘ (onceE g).symm := by
  rw [eye, submatrix_mulVec_equiv, one_mulVec]; rfl

end

/-! ### Unions -/

section

variable [Fintype J] (c : J → Clay)

@[implicit_reducible]
def sigma : Clay where
  I := Σ j, (c j).I
  V z := (c z.1).V z.2
  g z := (c z.1).g z.2

def sigmaE : (sigma c).Var ≃ (Σ j, (c j).Var) :=
  Equiv.sigmaAssoc (fun j => (c j).V)

lemma sigma_number : (sigma c).number = ∑ j, (c j).number :=
  Fintype.card_sigma

lemma sigma_size : (sigma c).size = ∑ j, (c j).size := by
  simp only [size, Fintype.card_congr (sigmaE c), Fintype.card_sigma, Nat.cast_sum]

lemma Thin.sigma {c : J → Clay} (h : ∀ j, (c j).Thin) : (sigma c).Thin :=
  fun z => h z.1 z.2

lemma Over.sigma {c : J → Clay} (h : ∀ j, (c j).Over K) : (sigma c).Over K :=
  fun z => h z.1 z.2

variable {R : J → Type} (A : ∀ j, Matrix (R j) (c j).Var ℂ)

def diag : Matrix (Sigma R) (sigma c).Var ℂ :=
  (blockDiagonal' A).submatrix id (sigmaE c)

def slot (j : J) (w : (c j).Var) : (sigma c).Var := (sigmaE c).symm ⟨j,w⟩

lemma diag_over (h : ∀ j, InMat K (A j)) : InMat K (diag c A) := by
  unfold diag
  refine InMat.submatrix ?_ _ _
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]; exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e]; exact K.zero_mem

lemma diag_mulVec (v) (j : J) (x : R j) :
    (diag c A *ᵥ v) ⟨j,x⟩ = (A j *ᵥ (v ∘ slot c j)) x := by
  rw [diag, submatrix_mulVec_equiv, Function.comp_id]
  unfold mulVec dotProduct
  rw [Fintype.sum_sigma, Fintype.sum_eq_single j]
  · simp only [blockDiagonal'_apply_eq, slot, Function.comp_apply]
  · intro i hij
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hij)]

lemma diag_surj (h : ∀ j, Surj (A j)) : Surj (diag c A) := by
  intro v
  choose w hw using (fun j => h j (v ∘ Sigma.mk j))
  refine ⟨(fun z => w z.1 z.2) ∘ sigmaE c, ?_⟩
  funext ⟨j,x⟩
  rw [diag_mulVec]
  exact congrFun (hw j) x

variable (s : ∀ j, (c j).Ink) (t : Stamp (fun j => (s j).portLayout))

abbrev nest : (sigma c).Ink := Stamp.nest s t

lemma nest_eval (v) (j : J) :
    (((nest c s t).stack (sigma c).g).mat *ᵥ v) ∘ slot c j =
      ((s j).stack (c j).g).mat *ᵥ (v ∘ t.ink j) := by
  funext ⟨i,x⟩
  rw [(s j).stack_eval]
  exact (nest c s t).stack_eval _ v ⟨j,i⟩ x

lemma sigma_panel (h : ∀ j, Surj (A j)) :
    (sigma c).panel (nest c s t) (diag c A) (diag_surj c A h) =
      t.stack (fun j => (c j).panel (s j) (A j) (h j)) := by
  apply gen_eq
  apply Matrix.ext_of_mulVec_single
  intro p
  funext ⟨j,x⟩
  rw [← mulVec_mulVec, diag_mulVec, nest_eval, mulVec_mulVec]
  exact (t.stack_eval (fun i => (c i).panel (s i) (A i) (h i)) _ j x).symm

lemma sigma_panel_book [Nonempty J] (h : ∀ j, Surj (A j)) :
    (sigma c).panel (nest c s (Stamp.book _)) (diag c A) (diag_surj c A h) =
      Gen.sigma (fun j => (c j).panel (s j) (A j) (h j)) :=
  sigma_panel c A s _ h

end

/-! ### Products -/

section

variable (c d : Clay)

@[implicit_reducible]
def prod : Clay where
  I := c.I × d.I
  V z := c.V z.1 × d.V z.2
  g z := (c.g z.1).prod (d.g z.2)

def prodE : (c.prod d).Var ≃ c.Var × d.Var where
  toFun z := (⟨z.1.1,z.2.1⟩, ⟨z.1.2,z.2.2⟩)
  invFun z := ⟨(z.1.1,z.2.1), z.1.2,z.2.2⟩

lemma prod_number : (c.prod d).number = c.number * d.number :=
  Fintype.card_prod _ _

lemma prod_size : (c.prod d).size = c.size * d.size := by
  rw [size, size, size, Fintype.card_congr (c.prodE d), Fintype.card_prod, Nat.cast_mul]

lemma Thin.prod {c d : Clay} (h : c.Thin) (k : d.Thin) : (c.prod d).Thin :=
  fun z => (h z.1).prod (k z.2)

lemma Over.prod {c d : Clay} (h : c.Over K) (k : d.Over K) : (c.prod d).Over K :=
  fun z => (h z.1).kron (k z.2)

variable (A : Matrix X c.Var ℂ) (B : Matrix Y d.Var ℂ)

def rect : Matrix (X × Y) (c.prod d).Var ℂ :=
  (A ⊗ₖ B).submatrix id (c.prodE d)

lemma rect_over (ha : InMat K A) (hb : InMat K B) : InMat K (c.rect d A B) :=
  (ha.kron hb).submatrix _ _

lemma rect_surj (ha : Surj A) (hb : Surj B) : Surj (c.rect d A B) :=
  surj_recols (ha.kron hb) _

variable (s : c.Ink) (t : d.Ink)

abbrev pair : (c.prod d).Ink := Stamp.prod s t

lemma stack_pair :
    ((c.pair d s t).stack (c.prod d).g).mat =
      ((s.stack c.g).mat ⊗ₖ (t.stack d.g).mat).submatrix (c.prodE d) id := by
  ext ⟨⟨i,j⟩,x,y⟩ ⟨p,q⟩
  change _ = (s.stack c.g).mat ⟨i,x⟩ p * (t.stack d.g).mat ⟨j,y⟩ q
  by_cases hp : p ∈ Set.range (s.ink i)
  · by_cases hq : q ∈ Set.range (t.ink j)
    · obtain ⟨a,rfl⟩ := hp
      obtain ⟨b,rfl⟩ := hq
      rw [s.stack_ink, t.stack_ink]
      exact (c.pair d s t).stack_ink _ (i,j) (x,y) (a,b)
    · rw [t.stack_zero _ _ _ hq, mul_zero]
      apply Stamp.stack_zero
      rintro ⟨⟨_,b⟩,h⟩; exact hq ⟨b, congrArg Prod.snd h⟩
  · rw [s.stack_zero _ _ _ hp, zero_mul]
    apply Stamp.stack_zero
    rintro ⟨⟨a,_⟩,h⟩; exact hp ⟨a, congrArg Prod.fst h⟩

lemma prod_panel (ha : Surj A) (hb : Surj B) :
    (c.prod d).panel (c.pair d s t) (c.rect d A B) (c.rect_surj d A B ha hb) =
      (c.panel s A ha).prod (d.panel t B hb) := by
  apply gen_eq
  rw [stack_pair, rect, submatrix_mul_equiv, ← mul_kronecker_mul]
  rfl

end

end Clay

/-! ## Expanding carded generators -/

/-- Realizable as a panel (exactly), with Q variables and these
complexity bounds. No limitation on tag choices here (each
variable does get its own local injection and the images are
disjoint). -/
def Cut (g : Gen X) (n : ℕ) (a : ℝ) : Prop :=
  ∃ (c : Clay) (s : c.Ink) (A : Matrix X c.Var ℂ) (ha : Surj A),
    c.Thin ∧ c.panel s A ha = g ∧ max 1 c.number ≤ n ∧ c.size ≤ a

lemma Wire.cut [Fintype X] {g : Gen X} (h : Wire g) :
    Cut g 1 (Fintype.card X) :=
  ⟨_, _, _, _, fun _ => h, Clay.eye_panel g, by simp [Clay.once_number],
    (Clay.once_size g).le⟩

lemma Cut.void [IsEmpty X] (g : Gen X) : Cut g 1 0 := by
  let c : Clay := {
    I := Empty
    V _ := Empty
    g i := isEmptyElim i }
  let s : c.Ink := {
    portLayout := g.portLayout
    ink i := isEmptyElim i
    loc i := isEmptyElim i
    inj := by rintro ⟨i,_⟩; exact isEmptyElim i }
  refine ⟨c,s,0,fun _ => ⟨0, Subsingleton.elim ..⟩,fun i => isEmptyElim i,
    Clay.gen_eq (Matrix.ext (fun x => isEmptyElim x)), ?_, ?_⟩
  · simp [Clay.number, c]
  · simp [Clay.size, Clay.Var, c]

lemma Clay.prod_number_le {c d : Clay} {n l : ℕ}
    (h : max 1 c.number ≤ n) (k : max 1 d.number ≤ l) :
    max 1 (c.prod d).number ≤ n * l := by
  rw [prod_number]
  rw [max_le_iff] at *
  exact ⟨one_le_mul_of_one_le_of_one_le h.1 k.1, Nat.mul_le_mul h.2 k.2⟩

lemma Clay.sigma_number_le [Fintype J] [Nonempty J] {c : J → Clay} {n : ℕ}
    (h : ∀ j, max 1 (c j).number ≤ n) :
    max 1 (sigma c).number ≤ Fintype.card J * n := by
  rw [sigma_number, max_le_iff]
  refine ⟨one_le_mul_of_one_le_of_one_le Fintype.card_pos
    (le_of_max_le_left (h Classical.ofNonempty)), ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => le_of_max_le_right (h j))

theorem carded_cut {g : Gen X} {n a} (h : Carded g n a) : Cut g n a := by
  induction h with
  | wire => exact (Wire.wire _).cut
  | pulse => exact (Wire.pulse _).cut
  | void => exact .void _
  | mono _ hk hb ih =>
    obtain ⟨_,_,_,_,t,e,p,q⟩ := ih
    exact ⟨_,_,_,_,t,e,p.trans hk,q.trans hb⟩
  | push _ M h ih =>
    obtain ⟨c,s,A,ha,t,rfl,p,q⟩ := ih
    exact ⟨_,_,_,_,t,c.panel_mul s A ha M h,p,q⟩
  | rows _ f h ih =>
    obtain ⟨c,s,A,ha,t,rfl,p,q⟩ := ih
    exact ⟨_,_,_,_,t,c.panel_rows s A ha f h,p,q⟩
  | prod _ _ ih jh =>
    obtain ⟨c,s,A,ha,tc,rfl,pc,qc⟩ := ih
    obtain ⟨d,t,B,hb,td,rfl,pd,qd⟩ := jh
    exact ⟨_,_,_,_,tc.prod td,c.prod_panel d A B s t ha hb,
      Clay.prod_number_le pc pd,(c.prod_size d).le.trans
        (mul_le_mul qc qd d.size_nonneg (c.size_nonneg.trans qc))⟩
  | sigma _ ih =>
    choose c s A h t e p q using ih
    exact ⟨_,_,_,_,Clay.Thin.sigma t,(Clay.sigma_panel_book c A s h).trans
      (congrArg Gen.sigma (funext e)),Clay.sigma_number_le p,
      (Clay.sigma_size c).le.trans (Finset.sum_le_sum fun i _ => q i)⟩

lemma Cut.tablet (p : PP X) {n a} (h : Cut p.gen n a) (hm : InMat K p.gen.mat) :
    ∃ (q : Tablet X) (s : q.clay.Ink), q.clay.Thin ∧ q.pack s = p ∧ q.Over K ∧
      max 1 q.clay.number ≤ n ∧ q.clay.size ≤ a := by
  cases p with
  | @mk k _ g =>
    change Cut g _ _ at h
    obtain ⟨c,s,A,ha,t,rfl,r,u⟩ := h
    let q : Tablet X := { clay := c, K := k, rs := A, surj := ha }
    exact ⟨q,s,t,rfl,⟨t.over K, t.coeffs s A ha hm⟩,r,u⟩

namespace Tablet

variable [Fintype X] (p : PP X)

@[implicit_reducible]
def castSingle : Tablet X where
  clay := Clay.once p.gen
  K := p.K
  rs := Clay.eye _
  surj := Clay.eye_surj _

lemma castSingle_pack : (castSingle p).pack (Clay.solo p.gen) = p :=
  congrArg (PP.mk p.K) (Clay.eye_panel p.gen)

lemma castSingle_over (h : InMat K p.gen.mat) : (castSingle p).Over K :=
  ⟨fun _ => h, Clay.eye_over _⟩

end Tablet

/-! ## Exact expansion of scrolls -/

variable {ι : Type} {m : ValuedScale ι} {d : Bulk ι} {W : Frame ι}

lemma FitsInk.std {c : ι → Clay} {s} (h : FitsInk m c s) :
    FitsInk m c (fun i => (c i).std) := by
  have le i : ((c i).std).portLayout.sites ⊆ (s i).portLayout.sites := by
    rw [Clay.std, Stamp.std_sites]
    exact (s i).sites_le
  refine ⟨h.rad.of_le (fun i => ?_), h.sites.of_le (fun i => Finset.card_le_card (le i))⟩
  refine div_le_div_of_nonneg_right ?_ (m.eps_pos i).le
  exact Finset.sup'_mono _ (le i) _

/-- No complexity losses (one variable). -/
theorem expand (p : Scroll m d W) :
    ∃ (q : ∀ i, Tablet (W i)) (t : Tray m d W q)
      (s : ∀ i, (q i).clay.Ink) (h : FitsInk m _ s), t.pack h = p := by
  let q i := Tablet.castSingle (p.pp i)
  let s i : (q i).clay.Ink := Clay.solo (p.pp i).gen
  have h : FitsInk m (fun i => (q i).clay) s := ⟨p.rad,p.sites⟩
  have f i : (q i).Over m.K := Tablet.castSingle_over _ (p.field i)
  have t : Tray m d W q := by
    refine ⟨⟨h.std, ?_, ?_, fun i => (f i).1⟩, fun i => (f i).2⟩
    · simpa only [q, Tablet.castSingle, Clay.once_size, PP.size] using p.size
    · simpa only [q, Tablet.castSingle, Clay.once_number, max_self] using m.polyn_one
  exact ⟨q,t,s,h,Scroll.ext (fun i => Tablet.castSingle_pack _)⟩

/-- Q-variable syntax really models the inductive carding constructors. -/
theorem expand_good {p : Scroll m d W} (g : p.Good) :
    ∃ (q : ∀ i, Tablet (W i)) (t : Tray m d W q)
      (s : ∀ i, (q i).clay.Ink) (h : FitsInk m _ s),
      (∀ i, (q i).clay.Thin) ∧ t.pack h = p := by
  obtain ⟨n,a,hn,ha,c⟩ := g
  choose q s thin e f r u using
    (fun i => Cut.tablet _ (carded_cut (c i)) (p.field i))
  have h : FitsInk m (fun i => (q i).clay) s := by
    have eq i : (p.pp i).portLayout = (s i).portLayout := congrArg PP.portLayout (e i).symm
    constructor
    · simpa only [eq] using p.rad
    · simpa only [eq] using p.sites
  have t : Tray m d W q := by
    refine ⟨⟨h.std, ?_, ?_, fun i => (f i).1⟩, fun i => (f i).2⟩
    · exact ha.of_le (fun i => div_le_div_of_nonneg_right (u i) (d.pos i).le)
    · obtain ⟨k,hk⟩ := hn
      exact ⟨k,hk.mono fun i hi => (Nat.cast_le.mpr (r i)).trans hi⟩
  exact ⟨q,t,s,h,thin,Scroll.ext e⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
