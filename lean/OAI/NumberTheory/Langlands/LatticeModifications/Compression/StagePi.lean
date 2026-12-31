module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Pi
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.Pivot

/-!
# Product presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

variable {I : Type} [Fintype I] {ι B : I → Type}
variable {M : I → Lab finiteKit} {D : I → ALab finiteKit}
variable {H : Geo finiteKit}

namespace Box

variable (b : ∀ i, Box (ι i))

/-- Product box. -/
def pi : Box (Sigma ι) := fun ij => b ij.1 ij.2

variable [∀ i, Fintype (ι i)]

def components : Parts (pi b).noise.lab (fun i => (b i).noise.lab) where
  get i x j := x ⟨i, j⟩
  isMap _ := True.intro
  bij := (show (pi b).noise.lab ≃ ((i : I) → (b i).noise.lab) from
    ⟨fun x i j => x ⟨i, j⟩, fun y ij => y ij.1 ij.2, fun _ => rfl, fun _ => rfl⟩).bijective

lemma thermal_pi (T : ℝ) :
    (pi b).thermal H T = tensPi (components b) (fun i => (b i).thermal H T) := by
  rw [← tile_id_eq]
  simp only [thermal, tile_tensPi]
  rw [Fintype.prod_sigma]
  rfl


end Box

namespace Catalyst

variable [∀ i, AddCommGroup (B i)]

def pi (a : ∀ i, Catalyst (ι i) (B i)) : Catalyst (Sigma ι) ((i : I) → B i) where
  C := ALab.fpi fun i => (a i).C
  q x i := (a i).q (combine.symm x i)

variable {a : ∀ i, Catalyst (ι i) (B i)}
variable {K : ∀ i, ML (ι i) (B i)} {J : ∀ i, Mark (ι i) (B i) (D i)}

lemma Covers.pi (h : ∀ i, (a i).Covers (K i) (J i)) :
    (pi a).Covers (ML.pi K) (Mark.pi J) where
  add _ hx _ hy := funext fun i => (h i).add _ (hx i) _ (hy i)
  surj c := by
    choose x hx he using fun i => (h i).surj (c i)
    exact ⟨combine x, hx, funext he⟩
  le _ hx i := (h i).le (hx i)
  ker x hx he := by
    rw [Mark.pi_J0]
    exact fun i => (h i).ker _ (hx i) (congrFun he i)

variable {R P : I → Lab finiteKit}
    {e : ∀ i, Gate (a i).C.lab ((R i).prod ((D i).lab.prod (P i)))}

set_option backward.isDefEq.respectTransparency.types false in
lemma IsChart.pi (h : ∀ i, (a i).IsChart (J i) (e i)) :
    (pi a).IsChart (Mark.pi J) ((Parts.fpi _).congrGate
      ((Parts.fpi R).prod ((Parts.fpi _).prod (.fpi P))) e) := by
  let g := (Parts.fpi _).congrGate
    ((Parts.fpi R).prod ((Parts.fpi _).prod (.fpi P))) e
  have ge c i : ((g c).1 i, (g c).2.1 i, (g c).2.2 i) = e i (c i) :=
    Parts.get_congrGate (.fpi _) ((Parts.fpi R).prod ((Parts.fpi _).prod (.fpi P))) e i c
  have gf c i : (g c).1 i = (e i (c i)).1 := congrArg Prod.fst (ge c i)
  have gs c i : (g c).2.1 i = (e i (c i)).2.1 := congrArg (·.2.1) (ge c i)
  constructor
  · intro c c'
    change (g c).1 = (g c').1 ↔ _
    rw [funext_iff]
    simp only [gf]
    constructor
    · intro hc
      choose j hj hj' using fun i => ((h i).residue ..).mp (hc i)
      exact ⟨combine j, hj, funext hj'⟩
    · rintro ⟨j, hj, hj'⟩ i
      exact ((h i).residue ..).mpr ⟨_, hj i, congrFun hj' i⟩
  · intro c j
    funext i
    change (g _).2.1 i = (g c).2.1 i + _
    rw [gs, gs]
    exact (h i).digit _ ⟨_, j.property i⟩


lemma signal_pi [Control H] {T : ℝ} (hc : ∀ i, (a i).Covers (K i) (J i))
    (hv : ∀ i, (J i).Valid) {x : ∀ i, State H (D i).lab} (ht : 0 ≤ T)
    (hx : ∀ i, Caps (D i) (x i) 0 T) :
    (pi a).signal (Mark.pi J) T (tensPi (.fpi (fun i => (D i).lab)) x) =
      tensPi (.fpi (fun i => (a i).C.lab)) (fun i => (a i).signal (J i) T (x i)) := by
  choose R P e he using fun i => (hc i).exists_chart (hv i)
  symm
  erw [(IsChart.pi he).eq_signal_iff (caps_tensPi (Parts.isAdd_fpi D) ht hx), push_tensPi]
  simp only [fun i => (he i).push_signal (hx i)]
  erw [tensPi_prod, tensPi_prod, tensPi_anchor, tensPi_zero]

end Catalyst

namespace Stage

variable [∀ i, AddCommGroup (B i)]

def pi (s : ∀ i, Stage (ι i) (B i)) : Stage (Sigma ι) ((i : I) → B i) :=
  ⟨Catalyst.pi fun i => (s i).a, Box.pi fun i => (s i).b⟩


variable {s : ∀ i, Stage (ι i) (B i)} {m : ∀ i, Msg (ι i) (B i) (M i)}
  {J : ∀ i, Mark (ι i) (B i) (D i)}

lemma grid_pi : grid ((pi s).b.mesh (Msg.pi m).σ) ((i : I) → B i) =
    ML.pi (fun i => grid ((s i).b.mesh (m i).σ) (B i)) := by
  ext x
  rw [ML.mem_pi]; simp only [mem_grid, Sigma.forall]; rfl

lemma Valid.pi (h : ∀ i, (s i).Valid (m i) (J i)) :
    (pi s).Valid (Msg.pi m) (Mark.pi J) where
  covers := by rw [grid_pi]; exact Catalyst.Covers.pi fun i => (h i).covers
  supports _ hu := by cases hu
  mem v := by rw [grid_pi]; exact fun i => (h i).mem (v i)

variable [∀ i, Fintype (ι i)]


def piParts (s : ∀ i, Stage (ι i) (B i)) (M : I → Lab finiteKit) :
    Parts (((pi s).a.C.lab.prod (pi s).b.noise.lab).prod (.fpi M))
      (fun i => ((s i).a.C.lab.prod (s i).b.noise.lab).prod (M i)) :=
  ((Parts.fpi (fun i => (s i).a.C.lab)).prod (Box.components (fun i => (s i).b))).prod (.fpi M)

private lemma state_pi (T : ℝ) (hn : ∀ i, (m i).smooth = none) :
    (pi s).b.state H (Msg.pi m).smooth T =
      tensPi ((Box.components (fun i => (s i).b)).prod (.fpi M))
        (fun i => (s i).b.state H (m i).smooth T) := by
  simp only [hn, Msg.pi_smooth, Box.state]
  erw [tensPi_prod, tensPi_zero, Box.thermal_pi]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma input_pi [Control H] (hs : ∀ i, (s i).Valid (m i) (J i))
    (hv : ∀ i, (J i).Valid) (hn : ∀ i, (m i).smooth = none)
    {T : ℝ} (ht : 0 ≤ T) {x : ∀ i, State H (D i).lab} (hx : ∀ i, Caps (D i) (x i) 0 T) :
    (pi s).input (Msg.pi m) (Mark.pi J) T (tensPi (.fpi (fun i => (D i).lab)) x) =
      tensPi (piParts s M) (fun i => (s i).input (m i) (J i) T (x i)) := by
  rw [← tile_id_eq]
  unfold input
  erw [Catalyst.signal_pi (fun i => (hs i).covers) hv ht hx, state_pi T hn]
  simp only [tile_push, tile_tens, tile_tensPi, Finset.prod_mul_distrib]
  erw [tile_tensPi, tile_tensPi]
  rfl


end Stage

namespace Trial

variable [∀ i, Fintype (ι i)] [∀ i, AddCommGroup (B i)]
variable {m : ∀ i, Msg (ι i) (B i) (M i)}
  {J : ∀ i, Mark (ι i) (B i) (D i)} {t : ∀ i, Trial (ι i) (B i) (M i)}

def pi (t : ∀ i, Trial (ι i) (B i) (M i)) :
    Trial (Sigma ι) ((i : I) → B i) (.fpi M) where
  change := block fun i => (t i).change
  coord v := combine fun i => (t i).coord (v i)
  stage := Stage.pi fun i => (t i).stage

omit [∀ i, Fintype (ι i)] in
lemma mark_pi : (pi t).mark (Mark.pi J) = Mark.pi (fun i => (t i).mark (J i)) :=
  Mark.push_block ..

lemma Good.pi {ε : ℝ} (he : 0 ≤ ε) (ht : ∀ i, (t i).Good (m i) (J i) ε) :
    (pi t).Good (Msg.pi m) (Mark.pi J) ε where
  change x := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    rintro ⟨i, j⟩
    have h := (ht i).change (fun j => x ⟨i, j⟩)
    apply ((norm_le_pi_norm _ j).trans h).trans
    apply mul_le_mul_of_nonneg_left _ he
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun k => norm_le_pi_norm (scaled (Msg.pi m).σ x) ⟨i, k⟩
  coord v := by
    rw [pi_norm_le_iff_of_nonneg he]
    rintro ⟨i, j⟩
    exact (norm_le_pi_norm _ j).trans ((ht i).coord (v i))
  tag v := funext fun i => (ht i).tag _
  valid := by rw [mark_pi]; exact Stage.Valid.pi fun i => (ht i).valid
  box ij := (ht ij.1).box _

open _root_.Filter

lemma tendsto_pi :
    Tendsto pi (Filter.pi fun i => trials (m i) (J i)) (trials (Msg.pi m) (Mark.pi J)) := by
  apply trials_basis.tendsto_right_iff.mpr
  intro ε he
  have h : ∀ᶠ t in Filter.pi (fun i => trials (m i) (J i)), ∀ i, (t i).Good (m i) (J i) ε :=
    eventually_all.mpr fun i =>
      (tendsto_eval_pi (fun i => trials (m i) (J i)) i).eventually (eventually_good he)
  exact h.mono fun _ ht => Good.pi he.le ht

lemma input_pi [Control H] {T ε : ℝ}
    (ht : ∀ i, (t i).Good (m i) (J i) ε)
    (hv : ∀ i, (J i).Valid) (hn : ∀ i, (m i).smooth = none)
    (hT : 0 ≤ T) {x : ∀ i, State H (D i).lab} (hx : ∀ i, Caps (D i) (x i) 0 T) :
    (pi t).input (Msg.pi m) (Mark.pi J) T (tensPi (.fpi (fun i => (D i).lab)) x) =
      tensPi (Stage.piParts (fun i => (t i).stage) M)
        (fun i => (t i).input (m i) (J i) T (x i)) := by
  rw [input, mark_pi]
  exact Stage.input_pi (fun i => (ht i).valid) (fun i => (t i).mark_valid (hv i)) hn hT hx

end Trial

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
