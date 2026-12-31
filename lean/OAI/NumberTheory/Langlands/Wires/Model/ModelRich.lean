module

public import OAI.NumberTheory.Langlands.Wires.Model
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.Recover
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Supply for models

When MDS is available in a model, an arrow whose graph is good
is a right fraction (on a window). A saturation condition therefore
suffices for the fraction property through all windows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Wires.Model

open scoped Ac
universe u
variable {N M C : Ac.{u}} [Abel C] [Depths C] [Measured C]
  {W : Wires N C} {F : AF M N} (A : W.Model F)
variable {X Y : M}

/-- Countable MDS in model. -/
structure Supply : Prop where
  sub (X Y : M) (d : ℕ → ℝ) (s : ∀ i, Sb (W.eval (d i) (F X))) (hs : ∀ i, A.Good (s i)) :
    ∃ f : W.Mat (F X) (F Y), A.Ok f ∧ ∀ i t,
      (len C).profile ((W.coeff f (d i)).push (s i)).obj t =
        min ((len C).profile (s i).obj t) (W.rank (F Y))
  quot (X Y : M) (d : ℕ → ℝ) (s : ∀ i, Sb (W.eval (d i) (F Y))) (hs : ∀ i, A.Good (s i)) :
    ∃ f : W.Mat (F X) (F Y), A.Ok f ∧ ∀ i t,
      (len C).profile (W.coeff f (d i) ≫ₐ (s i).proj).range.obj t =
        min ((len C).profile (s i).quot t) (W.rank (F X))

def Fraction (f : W.Mat (F X) (F Y)) : Prop :=
  ∃ a : W.Mat (F X) (F X), A.Ok a ∧ a.IsIso ∧ A.Ok (a ≫ₐ f)

def FractionAt {d : ℝ} (f : Mor (W.eval d (F X)) (W.eval d (F Y))) : Prop :=
  ∃ (a : W.Mat (F X) (F X)) (b : W.Mat (F X) (F Y)),
    A.Ok a ∧ A.Ok b ∧ (W.coeff a d).IsIso ∧ W.coeff a d ≫ₐ f = W.coeff b d

def Saturated : Prop :=
  ∀ {X Y} (f : W.Mat (F X) (F Y)),
    (∀ d, A.FractionAt (W.coeff f d)) → A.Fraction f

abbrev pass (W : Wires N C) (F : AF M N) (d : ℝ) {X Y} (f : Mor X Y) :=
  (W.eval d).map (F.map f)

def locus {d : ℝ} (f : Mor (W.eval d (F X)) (W.eval d (F Y))) :
    Sb (W.eval d (F (bip X Y))) :=
  (pass W F d bip.fst ≫ₐ f - pass W F d bip.snd).ker

variable [W.Rich] {d : ℝ}

theorem compress (s : A.Supply)
    {f : Mor (W.eval d (F X)) (W.eval d (F Y))}
    (hf : f.Epic) (hk : A.Good f.ker) :
    ∃ g : W.Mat (F Y) (F X), A.Ok g ∧ (W.coeff g d ≫ₐ f).IsIso := by
  have := W.depthBounded
  obtain ⟨g,hg,m⟩ := s.quot Y X (fun _ => d) (fun _ => f.ker) (fun _ => hk)
  let i := f.ker.proj_epic.iso hf f.ker.ker_proj
  have h : (W.coeff g d ≫ₐ f.ker.proj).Epic := by
    have k := (W.killed_eval _ _).quot f.ker
    apply (len_faithful C).epic_of_rk
    apply (len C).eq_of_profile_eq (k.sub _) k
    intro t _ _
    exact (m 0 t).trans (min_eq_left (((len C).profile_iso i t).trans_le (W.profile_eval_le ..)))
  have e : f.ker.proj ≫ₐ i.hom = f := Mor.Epic.iso_hom ..
  have h := h.seq i.hom_epic
  rw [Mor.seq_assoc, e] at h
  have h := (len_faithful C).epic_iff.mp h
  exact ⟨g,hg,(len_faithful C).isIso_iff.mpr ⟨h,h⟩⟩

omit [W.Rich] in
theorem fst_locus (f : Mor (W.eval d (F X)) (W.eval d (F Y))) :
    (pass W F d bip.fst).push (locus f) = ⊤ := by
  let u := pass W F d (bip.inl (X := X) (Y := Y)) + f ≫ₐ pass W F d bip.inr
  have a : u ≫ₐ pass W F d bip.fst = aid _ := by
    simp only [u, pass, Mor.add_seq, Mor.seq_assoc, ← AF.map_seq, bip.inl_fst, bip.inr_fst,
      AF.map_aid, AF.map_zero, Mor.seq_zero, add_zero]
  have b : u ≫ₐ pass W F d bip.snd = f := by
    simp only [u, pass, Mor.add_seq, Mor.seq_assoc, ← AF.map_seq, bip.inl_snd, bip.inr_snd,
      AF.map_zero, AF.map_aid, Mor.seq_aid, zero_add]
  refine top_unique ?_
  rw [← Mor.range_aid, ← a, Mor.range_seq]
  apply Mor.push_mono
  rw [locus, Mor.range_le_ker_iff, Mor.seq_sub, b, ← Mor.seq_assoc, a, Mor.aid_seq, sub_self]

theorem fractionAt (s : A.Supply)
    {f : Mor (W.eval d (F X)) (W.eval d (F Y))}
    (hf : A.Good (locus f)) : A.FractionAt f := by
  obtain ⟨Z,p,hp,e⟩ := hf
  let a := p ≫ₐ W.wire.map (F.map bip.fst)
  have ha : A.Ok a := A.seq hp (A.map _)
  have h : (W.coeff a d).Epic := by
    rw [Mor.epic_iff_range, coeff_seq, Mor.range_seq, e]
    exact fst_locus f
  obtain ⟨g,hg,k⟩ := A.compress s h (A.good_ker ha d)
  refine ⟨_,_,A.seq hg ha,A.seq hg (A.seq hp (A.map bip.snd)),k,?_⟩
  simp only [a, coeff_seq, coeff_wire, Mor.seq_assoc]
  have l := e.le
  rw [locus, Mor.range_le_ker_iff, Mor.seq_sub, sub_eq_zero] at l
  exact congrArg _ l

theorem fraction (s : A.Supply) (sat : A.Saturated)
    {f : W.Mat (F X) (F Y)} (hf : ∀ d, A.Good (locus (W.coeff f d))) :
    A.Fraction f :=
  sat _ fun d => A.fractionAt s (hf d)

theorem good_locus {f : W.Mat (F X) (F Y)} (hf : A.Ok f) (d) :
    A.Good (locus (W.coeff f d)) := by
  simpa only [locus, pass, coeff_sub, coeff_seq, coeff_wire] using
    A.good_ker (sub (A.seq (A.map bip.fst) hf) (A.map bip.snd)) d

end OAI.NumberTheory.Langlands.Wires.Model
