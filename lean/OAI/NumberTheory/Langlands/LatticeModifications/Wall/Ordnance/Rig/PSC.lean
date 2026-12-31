module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-!
# Cylindrical closed positive cone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig

open LinearAlgebra.Langlands

open Filter AG

variable {R : Roster} {S : Shape R} {A : Ordnance S}

def eventual (X : A.Rig) : PointedCone ℝ (EPicR X.farm.special.gd) where
  carrier := {L | ∀ᶠ Y in atTop, ∀ a : X.Arrow Y,
    EPicR.pull a.transplant.map L ∈ Y.farm.special.gd.weak}
  zero_mem' := Eventually.of_forall fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := by
    intro L M h k
    exact (Eventually.and h k).mono fun Y ⟨l,m⟩ a => by
      rw [map_add]; exact add_mem (l a) (m a)
  smul_mem' := by
    rintro ⟨t,ht⟩ L h
    exact Eventually.mono h fun Y k a => by
      change EPicR.pull _ (t • L) ∈ _
      rw [map_smul]
      exact PointedCone.smul_mem _ ht (k a)

/-- Closure of the cone of classes that become weak after refinement.
Written directly as the algebraic dual-dual condition. -/
def PSC (X : A.Rig) (L : EPicR X.farm.special.gd) : Prop :=
  ∀ f : EPicR X.farm.special.gd →ₗ[ℝ] ℝ, (∀ y ∈ X.eventual, 0 ≤ f y) → 0 ≤ f L

variable {X : A.Rig} {L M : EPicR X.farm.special.gd}

lemma weak_le_eventual : X.farm.special.gd.weak ≤ X.eventual :=
  fun _ h => Eventually.of_forall fun _ _ => GD.weak_pull _ h

lemma psc (h : L ∈ X.eventual) : X.PSC L := fun _ k => k _ h

lemma PSC.perturb (h : X.PSC L) (p : M ∈ X.farm.special.gd.positive) :
    L + M ∈ X.eventual := by
  rw [add_comm]
  exact PointedCone.mem_of_mem_algInterior <|
    PointedCone.add_dualDual_mem_algInterior (PointedCone.algInterior_mono weak_le_eventual p) h

lemma PSC.add (h : X.PSC L) (p : X.PSC M) : X.PSC (L + M) := by
  intro f k
  rw [map_add]
  exact add_nonneg (h _ k) (p _ k)

lemma PSC.smul (h : X.PSC L) {t : ℝ} (ht : 0 ≤ t) : X.PSC (t • L) := by
  intro f k
  rw [map_smul]
  exact mul_nonneg ht (h _ k)

lemma PSC.closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : E →ₗ[ℝ] EPicR X.farm.special.gd) :
    IsClosed {x | X.PSC (g x)} := by
  simp only [PSC,Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le continuous_const (f.comp g).continuous_of_finiteDimensional

lemma PSC.pull (h : X.PSC L) {Y} (a : X.Arrow Y) :
    Y.PSC (EPicR.pull a.transplant.map L) := by
  intro f k
  refine h (f.comp (EPicR.pull a.transplant.map)) fun y hy => k _ ?_
  exact Eventually.mono hy fun Z j b => by
    rw [← EPicR.pull_comp]
    specialize j (a.trans b)
    rw [Arrow.transplant_trans] at j
    exact j


lemma eventual_of_refine (g : A.Armed) {Y} (a : X.Arrow Y)
    (h : EPicR.pull a.transplant.map L ∈ Y.farm.special.gd.weak) :
    L ∈ X.eventual := by
  filter_upwards [eventually_ge_atTop Y] with Z hZ c
  obtain ⟨b⟩ := hZ
  rw [g.policy.uniq c.move (a.trans b).move, Arrow.transplant_trans]
  change EPicR.pull (b.transplant.map.trans a.transplant.map) L ∈ _
  rw [EPicR.pull_comp]; exact GD.weak_pull _ h

/-! ### Local version for Rank -/

def tested (X : A.Rig) (d : VDivR X.farm.param) (L : EPicR X.farm.special.gd) : Prop :=
  ∀ t : X.farm.param.Touch, 0 < t.eval d → Farm.Mild t L

def localCone (X : A.Rig) (d : VDivR X.farm.param) :
    PointedCone ℝ (EPicR X.farm.special.gd) where
  carrier := {L | ∀ᶠ Y in atTop, ∀ a : X.Arrow Y,
    Y.tested (a.transplant.fee d) (EPicR.pull a.transplant.map L)}
  zero_mem' := Eventually.of_forall fun _ _ => by rw [map_zero]; exact fun _ _ _ _ => zero_mem _
  add_mem' := by
    intro L M h k
    exact (Eventually.and h k).mono fun Y ⟨l,m⟩ a => by
      rw [map_add]; exact fun t p x q => add_mem (l a t p x q) (m a t p x q)
  smul_mem' := by
    rintro ⟨t,ht⟩ L h
    exact Eventually.mono h fun Y k a => by
      change Y.tested _ (EPicR.pull _ (t • L))
      rw [map_smul]
      exact fun r p x q => PointedCone.smul_mem _ ht (k a r p x q)

variable {d : VDivR X.farm.param}

lemma eventual_le_localCone : X.eventual ≤ X.localCone d :=
  fun _ h => Eventually.mono h fun _ k a t _ => Farm.mild_of_weak (k a) t

def localPSC (X : A.Rig) (d : VDivR X.farm.param) (L : EPicR X.farm.special.gd) : Prop :=
  ∀ f : EPicR X.farm.special.gd →ₗ[ℝ] ℝ, (∀ y ∈ X.localCone d, 0 ≤ f y) → 0 ≤ f L

lemma local_psc (h : L ∈ X.localCone d) : X.localPSC d L := fun _ k => k _ h

lemma PSC.localPSC (h : X.PSC L) : X.localPSC d L :=
  fun f k => h f fun _ hy => k _ (eventual_le_localCone hy)

lemma localPSC.perturb (h : X.localPSC d L) (p : M ∈ X.farm.special.gd.positive) :
    L + M ∈ X.localCone d := by
  rw [add_comm]
  exact PointedCone.mem_of_mem_algInterior <| PointedCone.add_dualDual_mem_algInterior
    (PointedCone.algInterior_mono (weak_le_eventual.trans eventual_le_localCone) p) h

lemma localPSC.closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : E →ₗ[ℝ] EPicR X.farm.special.gd) :
    IsClosed {x | X.localPSC d (g x)} := by
  simp only [localPSC,Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le continuous_const (f.comp g).continuous_of_finiteDimensional

lemma localPSC.pull (h : X.localPSC d L) {Y} (a : X.Arrow Y) :
    Y.localPSC (a.transplant.fee d) (EPicR.pull a.transplant.map L) := by
  intro f k
  refine h (f.comp (EPicR.pull a.transplant.map)) fun y hy => k _ ?_
  exact Eventually.mono hy fun Z j b => by
    rw [← EPicR.pull_comp]
    specialize j (a.trans b)
    rw [Arrow.transplant_trans] at j
    exact j

open Space

def zone (X : A.Rig) (d : VDivR X.farm.param) : Set X.farm.special.space.Pt :=
  {x | ∃ t : X.farm.param.Touch, 0 < t.eval d ∧ t.center ⤳ ptMap X.farm.spIncl x}

lemma tested_iff : X.tested d L ↔ ∀ x ∈ X.zone d, L ∈ X.farm.special.gd.weakAt x :=
  ⟨fun h x ⟨t,p,q⟩ => h t p x q, fun h t p x q => h x ⟨t,p,q⟩⟩

lemma zone_pull {Y} (a : X.Arrow Y) :
    Set.MapsTo (ptMap a.transplant.sp) (Y.zone (a.transplant.fee d)) (X.zone d) := by
  rintro x ⟨t,ht,hx⟩
  have e : X.farm.param.val (a.farmMap.map.app t.x) = Y.farm.param.val t.x := by
    have u : a.farmMap.layer.e = 1 := a.unit
    simp [a.farmMap.param_eq, u]
  let s : X.farm.param.Touch :=
    ⟨t.A, _, e.trans_ne t.hx, by rw [e]; exact t.norm⟩
  have q : t.eval (a.transplant.fee d) = s.eval d :=
    VDivR.eval_pull t.A t.hx a.farmMap.gdMap a.farmMap.away d
  refine ⟨s, ht.trans_eq q, ?_⟩
  have es : ptMap a.farmMap.map t.center = s.center := ptMap_point _ _ _
  change s.center ⤳ ptMap X.farm.spIncl (ptMap a.farmMap.special.map x)
  rw [← es, ← ptMap_comp, a.farmMap.comm, ptMap_comp]
  exact hx.map (continuous_ptMap _)

lemma tested.pull (h : X.tested d L) {Y} (a : X.Arrow Y) :
    Y.tested (a.transplant.fee d) (EPicR.pull a.transplant.map L) :=
  tested_iff.mpr fun x hx => GD.weakAt_pull _ x (tested_iff.mp h _ (zone_pull a hx))

lemma tested.localCone (h : X.tested d L) : L ∈ X.localCone d :=
  Eventually.of_forall fun _ a => h.pull a

lemma localCone_of_refine (g : A.Armed) {Y} (a : X.Arrow Y)
    (h : Y.tested (a.transplant.fee d) (EPicR.pull a.transplant.map L)) :
    L ∈ X.localCone d := by
  filter_upwards [eventually_ge_atTop Y] with Z hZ c
  obtain ⟨b⟩ := hZ
  rw [g.policy.uniq c.move (a.trans b).move, Arrow.transplant_trans]
  have p := h.pull b
  rw [← EPicR.pull_comp] at p
  exact p

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig
