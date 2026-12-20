module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Cabin
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Stylus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

variable {ι : Type} [Fintype ι]
local notation "Msg" => (Gal(K/ℚ) → Matrix ι ι K)
local notation "Endo" => ((ι → P.F) →ₗ[P.T] (ι → P.F))

/-- r is a realization of branch message M -/
def Letter (r : Endo) (M : Msg) :=
  ∃ A, penNib A = r ∧ ∀ i j, P.Represents X.j X.m (A i j) (fun σ => M σ i j)

def poem (M : Msg) : Endo :=
  penNib (Matrix.of (fun i j => P.portray X.j X.m (fun σ => M σ i j)))

lemma letter_poem (M : Msg) : X.Letter (X.poem M) M :=
  ⟨_,rfl,fun _ _ => P.represents_portray _ _ _⟩

lemma letter_zero : X.Letter (ι := ι) 0 0 := by
  refine ⟨0, ?_, fun _ _ _ => by simp⟩
  ext; change (0 : Matrix _ _ _).mulVec _ _ = 0; simp

lemma letter_float (A : Matrix ι ι K) :
    X.Letter (penNib (P.float A)) (fun _ => A) :=
  ⟨_,rfl,fun _ _ _ => rfl⟩

variable {X} {r s : (ι → P.F) →ₗ[P.T] (ι → P.F)} {M N : Gal(K/ℚ) → Matrix ι ι K}
namespace Letter

lemma add (h : X.Letter r M) (k : X.Letter s N) :
    X.Letter (r+s) (M+N) := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  refine ⟨_,penNib_add ..,fun i j σ => ?_⟩
  simp [a i j σ,b i j σ]


lemma sub (h : X.Letter r M) (k : X.Letter s N) :
    X.Letter (r-s) (M-N) := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  refine ⟨_,penNib_sub ..,fun i j σ => ?_⟩
  simp [a i j σ,b i j σ]

lemma mul (h : X.Letter r M) (k : X.Letter s N) :
    X.Letter (r.comp s) (M*N) := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  refine ⟨_,penNib_mul ..,fun i j σ => ?_⟩
  simp [Matrix.mul_apply,fun l => a i l σ,fun l => b l j σ]

lemma mono {Y : Cabin P} (h : Y.Letter r M) (l : X.Part Y) : X.Letter r M :=
  let ⟨_,e,a⟩ := h
  ⟨_,e,fun i j σ => P.atX_mono (l.beta σ) (a i j σ)⟩

lemma agree (h : X.Letter r M) (k : X.Letter s M) (x) :
    (r-s) x ∈ lanes ι X.ghost := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  rw [←penNib_sub,mem_lanes]; intro i
  refine sum_mem (fun j _ => ?_)
  change (A-B) i j * x j ∈ _
  rw [mul_comm,Matrix.sub_apply]
  exact P.I_mul _ (P.mem_I.mpr (by rw [code,map_sub,P.combine_B _ _
    (fun σ => (a i j σ).trans (b i j σ).symm),sub_self]))


lemma stable [PrismAPI] (h : X.Letter r M) (a : Gauge)
    (int : ∀ (σ : Gal(K/ℚ)) i j, ‖v (σ (M σ i j))‖ ≤ 1)
    (co : 1 ≤ a.shape ∨ ∀ g σ, IsInertia v g → M (g*σ) = M σ) :
    lanes ι (X.berth a) ≤ (lanes ι (X.berth a)).comap r := by
  obtain ⟨A,rfl,e⟩ := h
  refine (penNib_le ..).mpr (fun i j => ?_)
  rcases co with hs|hc
  · rw [berth,scale_shift,shift_le_shift]
    exact X.scale_sep ((e i j).mem_sep (fun _ => int ..)) hs
  · refine (X.on_berth a).scale_lat ((e i j).mem_lat (fun _ => int ..) (fun σ τ h => ?_))
    have d : IsInertia v (τ*σ⁻¹) := by
      intro x hx
      have l : ‖v (σ (σ.symm x))‖ ≤ 1 := by simpa
      change ‖v (τ (σ.symm x)) - v x‖ < 1
      simpa using P.c_residue h 0 (by simp) _ l
    rw [← hc _ σ d,inv_mul_cancel_right]

end Letter
end Cabin
end OAI.NumberTheory.RankCircuits.Square
