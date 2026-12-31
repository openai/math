module

public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Integral models within a wire system

A criterion on a subringoid of through arrows so that definable cuts
on each window are closed under pp-calculus. To be applied to the
diagonal specialization of paper five.

* Each integral matrix presents kernel and image on a window. Need
  another matrix to present each cut in the dual way.
* Generically (through), the matrix factors through a split epi onto
  rank ≤ target rank.
* Available periods at the desired width, compatible with any one
  matrix.
* Trick: factor the pair (matrix, period).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
universe u

variable {N M C : Ac.{u}} [Abel C] [Depths C] [Measured C]

/-- Integral through matrices. -/
structure Model (W : Wires N C) (F : AF M N) where
  Ok {X Y : M} : W.Mat (F X) (F Y) → Prop
  map {X Y} (f : Mor X Y) : Ok (W.wire.map (F.map f))
  add {X Y} {f g : W.Mat (F X) (F Y)} : Ok f → Ok g → Ok (f+g)
  seq {X Y Z} {f : W.Mat (F X) (F Y)} {g : W.Mat (F Y) (F Z)} :
    Ok f → Ok g → Ok (f ≫ₐ g)
  period {X Y} {f : W.Mat (F X) (F Y)} (hf : Ok f) (d : ℝ) :
    ∃ (p : W.Mat (F Y) (F Y)), Ok p ∧ W.Period p d ∧
    ∃ q, W.Delay q d ∧ f ≫ₐ p = q ≫ₐ f
  split {X Y} {f : W.Mat (F X) (F Y)} (hf : Ok f) :
    ∃ (Z : M) (b : W.Mat (F X) (F Z)) (e : W.Mat (F Z) (F X)),
      W.rank (F Z) ≤ W.rank (F Y) ∧ Ok b ∧ Ok e ∧
      e ≫ₐ b = aid _ ∧ b ≫ₐ e ≫ₐ f = f

namespace Model

variable {W : Wires N C} {F : AF M N} (A : W.Model F)
variable {X Y Y' Z : M} {d c : ℝ}

theorem id (X) : A.Ok (aid (W.wire (F X))) := by simpa using A.map (aid X)
theorem zero (X Y) : A.Ok (0 : W.Mat (F X) (F Y)) := by simpa using A.map (0 : Mor X Y)

variable {A}
theorem neg {f : W.Mat (F X) (F Y)} (hf : A.Ok f) : A.Ok (-f) := by
  simpa using A.seq (A.map (-aid X)) hf

theorem sub {f g : W.Mat (F X) (F Y)} (hf : A.Ok f) (hg : A.Ok g) : A.Ok (f-g) :=
  (sub_eq_add_neg f g).symm ▸ A.add hf (neg hg)

variable (A)

/-- A cut presented by the model, as an image. -/
def Good (p : Sb (W.eval d (F X))) : Prop :=
  ∃ (Z : M) (f : W.Mat (F Z) (F X)), A.Ok f ∧ (W.coeff f d).range = p

theorem good_range {f : W.Mat (F X) (F Y)} (hf : A.Ok f) (d) :
    A.Good (W.coeff f d).range := ⟨_,_,hf,rfl⟩

-- First, simultaneous splitting.
private theorem pair_split
    {f : W.Mat (F X) (F Z)} {p : W.Mat (F Y) (F Z)} (hf : A.Ok f) (hp : A.Ok p) :
    ∃ (T : M)
      (a : W.Mat (F X) (F T)) (h : W.Mat (F Y) (F T))
      (x : W.Mat (F T) (F X)) (y : W.Mat (F T) (F Y))
      (g : W.Mat (F T) (F Z)),
      W.rank (F T) ≤ W.rank (F Z) ∧
      A.Ok a ∧ A.Ok h ∧ A.Ok x ∧ A.Ok y ∧ A.Ok g ∧
      a ≫ₐ g = f ∧ h ≫ₐ g = p ∧ x ≫ₐ a + y ≫ₐ h = aid _ := by
  obtain ⟨T,b,e,hr,hb,he,s,k⟩ :=
    A.split (A.add (A.seq (A.map bip.fst) hf) (A.seq (A.map bip.snd) hp))
  refine ⟨T,_,_,_,_,_,hr,
    A.seq (A.map bip.inl) hb, A.seq (A.map bip.inr) hb,
    A.seq he (A.map bip.fst), A.seq he (A.map bip.snd),
    A.seq he (A.add (A.seq (A.map bip.fst) hf) (A.seq (A.map bip.snd) hp)), ?_, ?_, ?_⟩
  · rw [Mor.seq_assoc,k,Mor.seq_add, ← Mor.seq_assoc, ← Mor.seq_assoc _ _ p,
        ← AF.map_seq, ← AF.map_seq, ← AF.map_seq, ← AF.map_seq]
    simp
  · rw [Mor.seq_assoc,k,Mor.seq_add, ← Mor.seq_assoc, ← Mor.seq_assoc _ _ p,
        ← AF.map_seq, ← AF.map_seq, ← AF.map_seq, ← AF.map_seq]
    simp
  · rw [Mor.seq_assoc, Mor.seq_assoc e, ← Mor.seq_add,
        ← Mor.seq_assoc _ _ b, ← Mor.seq_assoc _ _ b, ← Mor.add_seq]
    simpa only [← AF.map_seq, ← AF.map_add, bip.total, AF.map_aid, Mor.aid_seq] using s

section
variable {A} {u v : Sb (W.eval d (F Z))}

omit [Depths C] [Measured C] in
private theorem ranges {X Y T Z : C}
    {a : Mor X T} {h : Mor Y T} {x : Mor T X} {y : Mor T Y}
    (e : x ≫ₐ a + y ≫ₐ h = aid _) (g : Mor T Z) :
    (a ≫ₐ g).range ⊔ (h ≫ₐ g).range = g.range := by
  refine (sup_le (Mor.range_seq_le ..) (Mor.range_seq_le ..)).antisymm ?_
  rintro z ⟨t,rfl⟩
  refine Sb.mem_sup_iff.mpr ⟨_, ⟨x t,rfl⟩, y t, ?_⟩
  rw [eq_sub_iff_add_eq, add_comm, ← Mor.seq_apply, ← Mor.seq_apply, ← Mor.add_apply, ← Mor.seq_assoc,
      ← Mor.seq_assoc, ← Mor.add_seq, e, Mor.aid_seq]

theorem Good.sup (hu : A.Good u) (hv : A.Good v) :
    A.Good (u ⊔ v) := by
  obtain ⟨X,f,hf,rfl⟩ := hu
  obtain ⟨Y,p,hp,rfl⟩ := hv
  obtain ⟨T,a,h,x,y,g,-,-,-,-,-,hg,rfl,rfl,e⟩ := A.pair_split hf hp
  have e' := congrArg (fun f => W.coeff f d) e
  simp only [coeff_add, coeff_seq, coeff_aid] at e'
  rw [coeff_seq, coeff_seq, ranges e']
  exact A.good_range hg _
end

omit [Depths C] [Measured C] in
private theorem pre {X Y T : C}
    {a : Mor X T} {h : Mor Y T} {x : Mor T X} {y : Mor T Y}
    (e : x ≫ₐ a + y ≫ₐ h = aid _) :
    a.pull h.range = (aid _ - a ≫ₐ x).range ⊔ (h ≫ₐ x).range := by
  have key (t) : a (x t) = t - h (y t) := by
    rw [eq_sub_iff_add_eq, ← Mor.seq_apply, ← Mor.seq_apply, ← Mor.add_apply, e, Mor.aid_apply]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro v ⟨w,hw⟩
    exact Sb.mem_sup_iff.mpr ⟨_, ⟨v,rfl⟩, w, by
      rw [Mor.sub_apply, Mor.aid_apply, Mor.seq_apply, Mor.seq_apply, hw, sub_sub_cancel]⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨y (a v), by rw [Mor.sub_apply, Mor.aid_apply, Mor.seq_apply, Mor.map_sub, key,
      sub_sub_cancel]⟩
  · rintro _ ⟨w,rfl⟩
    exact ⟨w - y (h w), by rw [Mor.seq_apply, key, Mor.map_sub]⟩

variable [W.Rich]

-- Apply the split to (f,p), obtaining (a,h) followed by g.
-- Through d, ker(g) = image(h) since hg is a period. Thus ker(f) is
-- good by the splitting formula for a⁻¹ image(h).
-- For the other direction we need compatibility: f followed by h
-- vanishes through d. Hence ker(h) = image(f) by length.
private theorem both {f : W.Mat (F X) (F Y)} (hf : A.Ok f) (d) :
    A.Good (W.coeff f d).ker ∧
    ∃ (T : M) (h : W.Mat (F Y) (F T)), A.Ok h ∧
      (W.coeff f d).range = (W.coeff h d).ker := by
  obtain ⟨p,hp,k,q,hq,c⟩ := A.period hf d
  obtain ⟨T,a,h,x,y,g,hr,ha,hh,hx,-,-,rfl,rfl,e⟩ := A.pair_split hf hp
  have hg : W.Reaches g d :=
    fun s => (k.reaches s).trans (by rw [coeff_seq]; exact Mor.range_seq_le ..)
  have r := le_antisymm hr hg.rank_le
  have e' := congrArg (fun f => W.coeff f d) e
  simp only [coeff_add, coeff_seq, coeff_aid] at e'
  constructor
  · rw [coeff_seq, Mor.ker_seq, ← k.exact r, pre e']
    rw [← coeff_seq, ← coeff_seq, ← coeff_aid W, ← coeff_sub]
    exact (A.good_range (sub (A.id X) (A.seq ha hx)) d).sup
      (A.good_range (A.seq hh hx) d)
  refine ⟨T,h,hh,?_⟩
  have c' : (a ≫ₐ g) ≫ₐ h = q ≫ₐ a :=
    hg.cancel_left r (by rw [Mor.seq_assoc, c, Mor.seq_assoc])
  have le : (W.coeff (a ≫ₐ g) d).range ≤ (W.coeff h d).ker := by
    rw [Mor.range_le_ker_iff, ← coeff_seq, c', coeff_seq, hq, Mor.zero_seq]
  have eq : (W.coeff (a ≫ₐ g) d).range = (W.coeff g d).range := by
    have z := ranges e' (W.coeff g d)
    rwa [← coeff_seq, ← coeff_seq, k.delay, Mor.range_zero, sup_bot_eq] at z
  by_contra ne
  have lt := (len_faithful C).sb_strictMono _ (lt_of_le_of_ne le ne)
  rw [eq] at lt
  have e1 := (len C).ker_add_rk (W.coeff g d)
  have e2 := (len C).ker_add_rk (W.coeff h d)
  rw [len_eval, ← k.exact r, r, Length.rk] at e1
  rw [len_eval, Length.rk] at e2
  exact (add_lt_add_right lt _).ne (e1.trans (e2.symm.trans (add_comm ..)))

theorem good_ker {f : W.Mat (F X) (F Y)} (hf : A.Ok f) (d) :
    A.Good (W.coeff f d).ker := (A.both hf d).1

omit [W.Rich] in
theorem good_top (X) (d) : A.Good (⊤ : Sb (W.eval d (F X))) := by
  simpa using A.good_range (A.id X) d

omit [W.Rich] in
theorem good_bot (X) (d) : A.Good (⊥ : Sb (W.eval d (F X))) := by
  simpa using A.good_range (A.zero X X) d

open Depths

omit [W.Rich] in
theorem good_D (X) (d t) : A.Good (D t (W.eval d (F X))) := by
  obtain ⟨p,hp,k,-⟩ := A.period (A.id X) t
  rw [← k.range]
  exact A.good_range hp d

theorem good_K (X) (d t) : A.Good (K t (W.eval d (F X))) := by
  obtain ⟨p,hp,k,-⟩ := A.period (A.id X) t
  rw [← k.ker]
  exact A.good_ker hp d

variable {A} {u v : Sb (W.eval d (F X))}

theorem Good.row (hu : A.Good u) :
    ∃ (Z : M) (f : W.Mat (F X) (F Z)), A.Ok f ∧ (W.coeff f d).ker = u := by
  obtain ⟨_,_,h,rfl⟩ := hu
  obtain ⟨Z,f,k,e⟩ := (A.both h d).2
  exact ⟨Z,f,k,e.symm⟩

omit [W.Rich] in
theorem Good.push (hu : A.Good u)
    {f : W.Mat (F X) (F Y)} (hf : A.Ok f) :
    A.Good ((W.coeff f d).push u) := by
  obtain ⟨_,_,h,rfl⟩ := hu
  rw [← Mor.range_seq, ← coeff_seq]
  exact A.good_range (A.seq h hf) _

theorem Good.pull (hu : A.Good u)
    {f : W.Mat (F Y) (F X)} (hf : A.Ok f) :
    A.Good ((W.coeff f d).pull u) := by
  obtain ⟨_,_,h,rfl⟩ := hu.row
  rw [← Mor.ker_seq, ← coeff_seq]
  exact A.good_ker (A.seq hf h) _

theorem Good.inf (hu : A.Good u) (hv : A.Good v) : A.Good (u ⊓ v) := by
  obtain ⟨_,_,h,rfl⟩ := hu
  rw [inf_comm, ← Mor.push_pull]
  exact (hv.pull h).push h

omit [W.Rich] in
theorem Good.down (hu : A.Good u) (e : c ≤ d) :
    A.Good ((W.down e _).push u) := by
  obtain ⟨_,_,h,rfl⟩ := hu
  rw [W.push_range]
  exact A.good_range h _

omit [W.Rich] in
theorem Good.lift (hu : A.Good u) (e : d ≤ c) :
    A.Good ((W.down e _).pull u) := by
  obtain ⟨_,_,h,rfl⟩ := hu
  rw [← W.push_range _ e, Mor.pull_push, W.down_ker]
  exact (A.good_range h c).sup (A.good_D ..)

end Model
end OAI.NumberTheory.Langlands.Wires
