module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Aerial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.ZeroLevel

/-! Descending a curve tape along a cover. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


section unit

variable [Phases]

private def oneD : P ≃ (Unit → P) := ⟨fun x _ => x,fun x => x (),fun _ => rfl, fun _ => rfl⟩

private def oneB (d : ℤ) : Matrix Unit Unit ℤ := Matrix.of (fun _ _ => d)

omit [Phases] in
private lemma oneB_act d t : (mp (oneB d) *ᵥ t) () = d*t () := by
  simp [oneB,mulVec,dotProduct]

private lemma deck_one [PhaseLaws] (d) (u) {l} (hl : Periods l) (x) :
    deck (oneB d) u l x = multiplier d (u ()) (l ()) (x ()) := by
  have e : ∀ z : Unit → P, z () • vp 1 = z := by
    intro z; ext ⟨⟩ : 1; simp
  simpa [along,e,oneB,deg,twist,mulVec,dotProduct] using
    deck_along (oneB d) u 1 0 (hl ()) (x ())

variable {C : Ac.{0}} [Abel C] [Space C] {X : C}

private lemma obeys_one [PhaseLaws] (d u) (f : (Unit → P) → El X) :
    obeys (oneB d) u f ↔ DeckWord d (u ()) (fun x => f (oneD x)) := by
  constructor
  · exact fun h x l hl => (h (oneD x) (show Periods (oneD l) from fun _ => hl)).trans
      (by rw [deck_one]; rfl; exact fun _ => hl)
  · intro h x l hl; rw [deck_one _ _ hl]; exact h (x ()) (hl ())

end unit


namespace Ribbon

variable {C : Ac.{0}} [Abel C] [Space C] {X : C} [Phases]

namespace Law

variable [Division] [TorsionData] [UnaryLaws] {S : Ribbon X} (h : S.Law)
variable {d : ℤ} {u : P} {f : P → El X}

include h

lemma with_phase (hf : f ∈ S.tape d u) {l} (hl : Period l) :
    (fun x => phase l x • f x) ∈ S.tape d (u+l) := by
  simpa using h.mul hf (show phase l ∈ code 0 l from (code_zero hl).symm ▸
    Submodule.subset_span (Set.mem_singleton _))

variable [PhaseLaws]

lemma shear (hf : f ∈ S.tape d u) (t) (ht : Period (d*t)) :
    (fun x => (phase (d*t) x)⁻¹ • f (x+t)) ∈ S.tape d u := by
  simpa using h.with_phase (h.shift hf t) ht.neg

private lemma fine (d u) : ((S.tape d (u ())).relab oneD).Fine (oneB d) u where
  obeys hf := (obeys_one ..).mpr (h.deck ((Tape.mem_relab ..).mp hf))
  move {f} hf t ht := by
    rw [Tape.mem_relab] at hf ⊢
    simp only [bend,pairing,Fintype.prod_unique,show (default : Unit) = () from rfl, oneB_act]
    exact h.shear hf (t ()) (oneB_act d t ▸ ht ())

private lemma fine_scaled (d u n) :
    ((S.tape (n^2*d) (n*u)).relab oneD).Fine (n^2 • oneB d) (n • oneD u) := by
  change ((S.tape _ (n*u)).relab oneD).Fine (oneB (n^2*d)) (n • oneD u)
  rw [show n*u = (n • oneD u) () by simp [oneD]]
  exact h.fine ..

variable (n : ℤ) [NeZero n]

lemma rollback : ∃ R, S.Rollback R n := by
  choose T hT using fun d u => (h.fine_scaled d u n).descend (by ext ⟨⟩ ⟨⟩; rfl)
  refine ⟨⟨fun d u => (T d u).relab oneD.symm⟩,fun {d u f} => ?_⟩
  change f ∈ (T d u).relab oneD.symm ↔ _
  rw [Tape.mem_relab,hT,Tape.mem_relab,obeys_one]
  simp [oneD]

lemma rollback_mass [Measured C] {R} (hr : S.Rollback R n) (hd : d ≠ 0) :
    (S.tape (n^2*d) (n*u)).mass ≤ (n:ℝ)^2 * (R.tape d u).mass := by
  rw [← pow_one ((n:ℝ)^2)]
  refine (h.fine_scaled d u n).mass (by ext ⟨⟩ ⟨⟩; rfl) ?_ ((R.tape d u).relab oneD) ?_
  · intro x
    exact ⟨fun i => x i / d, funext fun ⟨⟩ => by
      rw [oneB_act, mul_div_cancel₀ _ (by exact_mod_cast hd)]⟩
  · intro f hf ho
    rw [Tape.mem_relab] at hf ⊢
    refine hr.mpr ⟨?_, (obeys_one ..).mp ho⟩
    convert hf using 1; funext x; congr 1; ext ⟨⟩ : 1; simp [oneD]


end Law
end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
