module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.EnergyBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.OrbitSwitches

/-!
# The price of turning triangles into isolated doubles

*Arithmetic estimates* Theorem C.13 proof, quantitative switch estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
universe u

section
variable {ι : Type} {X : Type u} [MetricSpace X] [WSpace X] [Space X]

/-- Tariff sampled on the m-th dyadic refinement. -/
def draw (R : Formula) (M : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X) (m : ℕ) : ℝ :=
  tariff R (M.refine m) (loom g m) (fun i => loom f m i core)

/-- Single double. -/
def bead (R : Formula) (b : Bool) (g : Cloth Bool) (f : ℂ → X) (m : ℕ) : ℝ :=
  draw R (Mesh.pair b) g (fun _ => f) m

def zoomCloth {n : ℕ} (g : Cloth ι) (v : Panel n) : Cloth ι :=
  fun i => loom g n (i,v)

/-- All doubles in the n-th dyadic refinement of a face, sampled at depth m. -/
def pearl (R : Formula) (b : Bool) (g : Cloth Bool) (f : ℂ → X) (m n : ℕ) : ℝ :=
  ∑' v : Panel n, bead R b (zoomCloth g v) (f ∘ v.map) m

def duo (g h : Cloth ι) (i : ι) : Cloth Bool :=
  fun b z => cond b (h i z) (g i z)

end

variable {K A c : ℝ} {R : Formula} {ι : Type} {g h : Cloth ι}

lemma Tuned.duo (hg : Tuned K g) (hh : Tuned K h) (i) : Tuned K (duo g h i) := by
  rintro (_|_)
  exacts [hg i, hh i]

lemma Tuned.zoom (hg : Tuned K g) {n} (v : Panel n) : Tuned K (zoomCloth g v) :=
  fun _ => hg.refine n _

lemma Recipe.tiny (hR : Recipe K A c R) (M : Mesh ι) (hg : Tuned K g) (i) :
    Tiny A c (pour R M g i) :=
  (hR.profile _ (hg i)).tiny

lemma Recipe.radius_pos (hR : Recipe K A c R) : 0 < c ^ A / A :=
  div_pos (Real.rpow_pos_of_pos hR.small.1 _) ((by norm_num : (0:ℝ) < 8).trans_le hR.eight)

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
  [MeshCosts.ConformalMeshes] [MeshEnergyBounds] [Charge.{u}]
  [Finite ι] {M N : Mesh ι} {L : ℝ≥0} {f : ι → ℂ → X}

private lemma draw_split (hR : Recipe K A c R)
    (hM : M.Closed) (hg : Tuned K g)
    {κ τ : Type} [Finite κ] [Finite τ] {N : κ → Mesh τ} {e : κ → τ → ι}
    (he : ∀ j, (N j).Component M (e j))
    (bij : Function.Bijective (Function.uncurry e)) (m : ℕ) :
    draw R M g f m = ∑' j, draw R (N j) (g ∘ e j) (f ∘ e j) m :=
  tariff_split hR (hM.refine m) (hg.refine m)
    (fun j => (he j).refine m)
    ((bij.prodMap Function.bijective_id).comp (Equiv.prodAssoc _ _ _).symm.bijective) _

variable [Gluing.{u}]

private lemma cheap (hR : Recipe K A c R) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {τ : Type} [Finite τ] (s : τ → Bool)
      {g : Cloth τ} {f : τ → ℂ → X} {L},
      Tuned K g → FaceLip L f →
        Mesh.SwitchBound k s f (fun M => tariff R M g (fun i => f i core)) (C * (L:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := Gluing.estimate.{u} k hR.one recipe_width_pos
    hR.radius_pos
  refine ⟨C,hC,?_⟩
  intro τ _ s g f L hg lip M N m n ms ns fm fn mb nb k' a ha
  obtain ⟨_,_,_,_,_,_,B,sB⟩ := (hR.pack M hg).make m hg.smooth
  obtain ⟨_,_,_,_,_,_,D,sD⟩ := (hR.pack N hg).make n hg.smooth
  dsimp
  rw [tariff_eq B sB, tariff_eq D sD]
  have eq := ms.trans ns.symm
  have sits := sD
  rw [show pour R N g = pour R M g from by unfold pour; rw [eq]] at sits
  rw [show (fun i => f i core) = (fun i => f i (pour R M g i 0)) by
    ext i; rw [(hR.tiny M hg i).heart]]
  refine h (a := a) B D eq mb nb hg.bound sB sits
    (fun i => Or.inl (hR.tiny M hg i).inner) lip fm fn k' ?_
  intro e he
  change dist (Mesh.atMid f e) _ ≤ _
  rw [ha e he, dist_self]
  exact mul_nonneg (zero_le_one.trans hR.one) L.coe_nonneg

def twinDraw {ι : Type} {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    (R : Formula) (M : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X) (m n : ℕ) : ℝ :=
  draw R (M.refine n) (loom g n) (loom f n) m

open Bobbin

theorem flip (hR : Recipe K A c R) :
    ∃ C : ℝ, ∀ {M N : Mesh ι} {g h : Cloth ι} {L} {f : ι → ℂ → X},
      Tuned K g → Tuned K h → FaceLip L f →
      M.Closed → N.Closed → N.neg = M.rev.neg →
      M.Fits f → N.Fits f → ∀ m n,
      |twinDraw R M g f m n + twinDraw R N h f m n -
          ∑' i, pearl R (M.neg i) (duo g h i) (f i) m n| ≤
        C * (L:ℝ)^2 * MetricMesh.step m := by
  obtain ⟨k,_,spin⟩ := spin_pair.{u} (Nat.card ι) K hR.one
  obtain ⟨D,hD,b⟩ := cheap (X := X) hR k
  refine ⟨k*(D*k^2),?_⟩
  intro M N g h L f hg hh hf hM hN eq fm fn m n
  have e : (N.refine n).neg = (M.refine n).rev.neg := by
    funext i
    rw [Mesh.rev_neg,Mesh.refine_neg,Mesh.refine_neg,eq]
    rfl
  let P := M.refine n
  let Q := N.refine n
  let F := loom f n ∘ (Prod.fst : ((ι × Panel n) × Bool) → _)
  let d := Function.uncurry (duo (loom g n) (loom h n))
  have hd : Tuned K d := fun _ => (hg.refine n).duo (hh.refine n) _ _
  have c := (hM.refine n).stack (hN.refine n)
  have e₁ : twinDraw R M g f m n + twinDraw R N h f m n = draw R (P.stack Q) d F m := by
    rw [draw_split (f := F) hR c hd (P.component_stack Q)
      (Equiv.prodComm ..).bijective, tsum_fintype, Fintype.sum_bool, add_comm]
    rfl
  have e₂ : (∑' i, pearl R (M.neg i) (duo g h i) (f i) m n) = draw R P.split d F m := by
    rw [draw_split (f := F) hR P.closed_split hd P.component_split Function.bijective_id,
      Mesh.refine_neg_eq, Summable.tsum_prod .of_finite]
    rfl
  rw [e₁,e₂]
  have scale (τ j) := (Slant.scale_dyadic τ j).mono (step_pos j).le hR.one
  have h₁ := step_pos m
  have h₂ := step_pos n
  have ready := spin (A := (MetricMesh.step m)⁻¹) (h := MetricMesh.step m * MetricMesh.step n)
    le_rfl hM hN hg.smooth hh.smooth hg.bound hh.bound hf fm fn
    ((one_le_inv₀ h₁).mpr (step_le_one m)) (mul_pos h₁ h₂)
    (by rw [inv_mul_cancel_left₀ h₁.ne']; exact scale ..)
    (by rw [inv_inv]; exact scale ..)
    (Slant.facets_dyadic hM n) (Slant.facets_dyadic hN n) e
    (Slant.facets_dyadic c m) (Slant.facets_dyadic P.closed_split m)
  have eq {τ} (f : τ → ℂ → X) (j) : (Slant.dyadic τ j).prev f = loom f j := by
    -- as Triangulation.AveryProof
    funext i; rw [Slant.prev, Slant.dyadic_atPt]; rfl
  rw [eq,eq] at ready
  refine ((settle ready hD).2.2 (b _ (hd.refine m) ready.lip)).2.trans_eq ?_
  rw [div_inv_eq_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
