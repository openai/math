module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Cash

import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.Geometry.Langlands.DisplacementConv

/-!
# Rectangle receipts

A rectangle in the integrating system is compared with a generic cut
after projecting to a seat. We propagate receipts (upper and lower mass
bounds and containment witnesses) up the tensor tree. The gate and
displacement calculations are the tensor rule for `Covers`; row
isomorphisms handled here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open CategoryTheory.Langlands Geometry.Langlands

section

open FB _root_.MeasureTheory

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}] [LengthComplete C]

variable {A B : Row (FB C)} {w lo hi : ℝ}

lemma Covers.zero (w) (U : Sb (gen C A.obj)) :
    Covers w (0 : system C A) U 1 1 := by
  refine ⟨zero_le_one, ?_, 0, le_refl _, le_rfl, le_rfl, ?_⟩
  · rw [face_eq, profit_zero le_rfl, LMS.mass, sub_zero]
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [displacement_univ, LMS.mass])

lemma Covers.act {x : system C A} {U} (e : A.Iso B)
    (h : Covers w x U lo hi) :
    Covers w ((system C).act e x) (((gen C).iso e.toIsoA).sub U) lo hi := by
  have eq (z : system C A) : displacement 0 ((system C).act e z) = displacement 0 z := by
    rw [← (system C).act_zero e]
    refine displacement_of_gap (fun t => ?_)
    rw [← LMS.act_shift, LMS.gap_act]
  obtain ⟨h₀,hx,y,g,k,hy,p⟩ := h
  refine ⟨h₀, ?_, _, ?_, (system C).act_mono e k, ?_, ?_⟩
  · rw [face, eq]; exact hx
  · rw [Gate, ← (system C).act_zero e, Row.val_asCell_act, Row.val_asCell_act]
    exact Grants.reframe _ g
  · simpa using (system C).act_mono e hy
  · rw [ceil, eq]; exact p

end

open EN ArithmeticIntersections Arith

variable [HaveSys] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R] {p : Nat.Primes}
  [(B.prime p).Central]
variable (f : Festival B T R) (e : EncoreSeat (B.prime p))

abbrev vox := (f.soloist e.s).vox
abbrev singRow := f.lift.singRow 1 e.s

variable {A A' : Lab K}

def read (x : Room f p A) : FB.system e.C (singRow f e A) :=
  e.s.emb ((B.prime p).sections.rep x e.s.e)

def Pays (w : ℝ) (x : Room f p A) (U : (vox f e).cuts A) (lo hi : ℝ) : Prop :=
  (B.prime p).sections.Good x ∧ Covers w (read f e x) U lo hi

variable {f e} {w lo hi : ℝ}

lemma Pays.mono {x : Room f p A} {U lo' hi'} (h : Pays f e w x U lo hi)
    (hn : 0 ≤ lo') (hl : lo' ≤ lo) (hr : hi ≤ hi') : Pays f e w x U lo' hi' :=
  ⟨h.1, h.2.mono hn hl hr⟩

lemma Pays.zero (U : (vox f e).cuts A) :
    Pays f e w (0 : Room f p A) U 1 1 := by
  refine ⟨(B.prime p).sections.good_zero _, ?_⟩
  rw [read, LMS.Sections.rep_zero_exact, LMS.Embedding.map_zero]
  exact Covers.zero (A := singRow f e A) w U

lemma Pays.act {x : Room f p A} {U} (h : Pays f e w x U lo hi)
    (g : Lab.Gate A A') :
    Pays f e w ((B.prime p).system.act ((reg f).iso g) x)
      ((vox f e).weave.act g U) lo hi := by
  refine ⟨h.1.act _, ?_⟩
  rw [read, h.1.rep_act, e.s.emb.map_act]
  exact h.2.act (e.s.rows.rowIso ((reg f).iso g))

lemma Pays.mul (conv : (FB.system e.C).Convolution)
    {x : Room f p A} {U} (h : Pays f e w x U lo hi)
    {y : Room f p A'} {V l r} (k : Pays f e w y V l r) :
    Pays f e w ((B.prime p).system.act ((reg f).mulIso A A')
      ((B.prime p).system.mul x y)) ((vox f e).weave.mul U V)
      (lo*l) (hi*r) := by
  refine ⟨(h.1.mul k.1).act _, ?_⟩
  rw [read, (h.1.mul k.1).rep_act, h.1.rep_mul k.1, e.s.emb.map_act,
    e.s.emb.map_mul]
  let R' := (f.soloist e.s).rep
  have eq : (vox f e).weave.mul U V =
      ((gen e.C).iso (R'.tensIso A A')).sub (U.tensor V) := by
    rw [← R'.fiber_tensIso]
    rfl
  rw [eq]
  let i := e.s.rows.mulIso (f.lift.row 1 A) (f.lift.row 1 A')
  let j := e.s.rows.rowIso ((reg f).mulIso A A')
  have hp := (h.2.tensor conv k.2).act (i.trans j)
  rw [LMS.act_trans] at hp
  exact hp

variable {ι : Type} [DecidableEq ι] {κ : ι → Lab K}

lemma pays_fold (conv : (FB.system e.C).Convolution)
    (x : ∀ i, Room f p (κ i)) (U : ∀ i, (vox f e).cuts (κ i))
    (l r : ι → ℝ) {a} (t : Tree a)
    (h : ∀ i ∈ a, Pays f e w (x i) (U i) (l i) (r i)) :
    Pays f e w (fold (reg f) x t) ((vox f e).weave.tuck U a) (a.prod l) (a.prod r) := by
  induction t with
  | nil => rw [fold, Finset.prod_empty, Finset.prod_empty]; exact .zero _
  | single i =>
    rw [fold, Weaver.tuck_single, Finset.prod_singleton, Finset.prod_singleton]
    exact (h i (Finset.mem_singleton_self i)).act _
  | @cat a b c hab _ _ ih jh =>
    have hp := (ih fun i hi => h i (hab.left hi)).mul conv (jh fun i hi => h i (hab.right hi))
    have prod (g : ι → ℝ) : c.prod g = a.prod g * b.prod g := hab.eq ▸ Finset.prod_union hab.disj
    rw [fold, ← Weaver.tuck_merge _ _ hab, prod, prod]
    exact hp.act _

lemma pays_batch (conv : (FB.system e.C).Convolution)
    (x : ∀ i, Room f p (κ i)) (U : ∀ i, (vox f e).cuts (κ i))
    (l r : ι → ℝ) (a : Finset ι)
    (h : ∀ i ∈ a, Pays f e w (x i) (U i) (l i) (r i)) :
    Pays f e w (batch (reg f) x a) ((vox f e).weave.tuck U a) (a.prod l) (a.prod r) :=
  pays_fold conv x U l r _ h

section Bill

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
    (r : Station I l y) (A : Badges) (d : I → Badge → ℝ)

variable (f e)
variable [Complete B.R]

omit [VelocityKit] [B.R.NeutralTensor] in
lemma length_eq (b : Menu r A) (a : ArrayOf r A) (i) :
    length f r A d b a i e.s.e =
    gap (choosePile 0 (a i) (fun x => read f e (rectangle f r A d i x))
      (fun x => b ⟨i,x⟩)) 0 / unit f r A i := by
  rw [length, ← e.s.emb.gap_map, rep_offer, choosePile_map _ (e.s.emb.map_sup)
    (e.s.emb.map_shift), e.s.emb.map_zero]
  rfl

lemma bill (v : Viewport U) (b : Menu r A) (a : ArrayOf r A) (i)
    (hv : v.width i = 1) (w δ : ℝ) (hw : 0 ≤ w) (hd : w ≤ v.W i)
    (hn : 0 ≤ δ) (hb : ∀ x ∈ a i, b ⟨i,x⟩ ≤ w)
    (h : ∀ x ∈ a i, ∃ l, l ≤ rk (r.cut (vox f e) ⊤ A i x) ∧
      Pays f e (v.W i) (rectangle f r A d i x) (r.cut (vox f e) ⊤ A i x) l (l + δ)) :
    |length f r A d b a i e.s.e - (cap f r A e).cost v b a i| ≤
      ((a i).card * δ / unit f r A i) * w := by
  let row := singRow f e (r.lab R ⊤ A i)
  have dim : row.dim = 1 := (e.s.rows.row_dim _).trans (f.lift.dim ..)
  have bound := invoice (s := a i) (A := row)
    (fun x => read f e (rectangle f r A d i x))
    (r.cut (vox f e) ⊤ A i) (fun x => b ⟨i,x⟩) (fun _ => δ)
    hw hd (by
      intro x hx
      obtain ⟨l,hl,hp⟩ := h x hx
      exact ⟨hb x hx,hn,l,by rwa [dim, inv_one, one_mul], _, hd, hp.2⟩)
  rw [dim, inv_one, one_mul, Finset.sum_const, nsmul_eq_mul] at bound
  have upos : 0 < unit f r A i := Station.unit_pos ..
  have uc : (cap f r A e).unit i = unit f r A i := Reserve.top_unit ..
  rw [length_eq, Capsule.cost, hv, one_mul, uc, ← sub_div, abs_div, abs_of_pos upos,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ upos.le
  simp only [Capsule.item, hv, one_mul]
  exact bound

end Bill

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
