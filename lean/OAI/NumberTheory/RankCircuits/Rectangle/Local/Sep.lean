module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Colors
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Interpolate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable (j : Shift J) (m : ℕ)

def sep := ⨅ σ, P.lat (P.B j m σ)

variable {a b : P.F}

lemma mem_sep : a ∈ P.sep j m ↔ ∀ σ, a ∈ P.lat (P.B j m σ) :=
  Submodule.mem_iInf _

lemma lat_sep : P.lat (P.X j ^ m) ≤ P.sep j m :=
  le_iInf fun σ => P.lat_mono (P.B_dvd _ _ σ)

lemma on_sep : P.On (P.X j ^ m) (P.sep j m) :=
  (P.on_lat _).mono (P.lat_sep ..)

lemma stitch_sep {a} (h : ∀ σ, a σ ∈ P.lat (P.B j m σ)) :
    P.stitch j m a ∈ P.sep j m :=
  (P.mem_sep j m).mpr fun σ => (P.on_lat _).of_eq (P.stitch_at ..) (h σ)

lemma sep_iff : a ∈ P.sep j m ↔
    ∃ r : Gal(K/ℚ) → P.T,
      P.atX (P.X j ^ m) a = P.atX (P.X j ^ m) (P.stitch j m (fun σ => P.ι (r σ))) := by
  constructor
  · simp only [mem_sep, mem_lat]
    intro h
    choose r hr using h
    exact ⟨r, P.combine_B _ _ fun σ => by rw [P.stitch_at,hr]⟩
  · rintro ⟨r,e⟩
    exact (P.on_sep ..).of_eq e (P.stitch_sep _ _ (fun _ => P.ι_lat _ _))


lemma sep_scale (ha : a ∈ P.sep j m) : a ⊡ P.sep j m ≤ P.sep j m := by
  rw [scale_le]
  intro b hb
  rw [mem_sep] at *
  exact fun _ => P.lat_mul (ha _) (hb _)

lemma sep_pad {n : ℕ} (h : m ≤ n) :
    P.sep j n ⊔ P.I (P.X j ^ m) = P.sep j m := by
  apply le_antisymm
  · refine sup_le ?_ (P.on_sep ..)
    exact iInf_mono fun _ => P.lat_mono (pow_dvd_pow _ h)
  · intro a ha
    simp only [mem_sep,mem_lat] at ha
    choose r hr using ha
    exact P.mem_pad.mpr
      ⟨_, P.stitch_sep _ n (a := fun σ => P.ι (r σ)) (fun _ => P.ι_lat _ _),
        P.combine_B _ _ fun σ => (hr σ).trans
          (P.atX_mono (pow_dvd_pow _ h) (P.stitch_at j n (fun σ => P.ι (r σ)) σ)).symm⟩


/-- Represents branch values modulo a slot -/
def Represents (a : P.F) (y : Gal(K/ℚ) → K) :=
  ∀ σ, P.atX (P.B j m σ) a = P.atX (P.B j m σ) (P.κ (y σ))

def portray (y : Gal(K/ℚ) → K) : P.F :=
  P.stitch j m (fun σ => P.κ (y σ))

lemma represents_portray (y) : P.Represents j m (P.portray j m y) y :=
  fun σ => P.stitch_at _ _ _ σ

variable [PrismAPI]

lemma κ_lat_beta {i y} (hy : IntegralNode v i y) :
    P.κ y ∈ P.lat (P.β i ^ m) := by
  obtain ⟨r,h⟩ := P.interpolate (s := {i}) (g := id) (y := fun _ => y)
    (Set.injOn_id _) (by simpa) (by intros; rfl) (fun _ => m)
  exact P.mem_lat.mpr ⟨r,(h i (Finset.mem_singleton_self i)).symm⟩

variable {P j m} {y : Gal(K/ℚ) → K}

lemma Represents.mem_sep (ha : P.Represents j m a y)
    (hy : ∀ σ, IntegralNode v (j,σ) (y σ)) :
    a ∈ P.sep j m :=
  (P.mem_sep ..).mpr (fun σ => (P.on_lat _).of_eq (ha σ) (P.κ_lat_beta _ (hy _)))

lemma Represents.mem_lat (ha : P.Represents j m a y)
    (hy : ∀ σ, IntegralNode v (j,σ) (y σ))
    (co : ∀ σ τ, 0 < P.c (j,σ) (j,τ) → y σ = y τ) :
    a ∈ P.lat (P.X j ^ m) := by
  obtain ⟨r,h⟩ := P.interpolate (s := Finset.univ)
    (fun _ _ _ _ e => congrArg Prod.snd e) (g := fun σ => (j,σ)) (fun σ _ => hy σ)
      (fun _ _ _ _ => co _ _) (fun _ => m)
  exact P.mem_lat.mpr ⟨r, P.combine_B _ _ (fun σ => (ha σ).trans
    (h σ (Finset.mem_univ σ)).symm)⟩

end OAI.NumberTheory.RankCircuits.WPrism
