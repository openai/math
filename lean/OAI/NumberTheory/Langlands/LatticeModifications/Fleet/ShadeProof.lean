module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Lamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Marquee
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Window

/-!
# Proof of the shutter laws
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open scoped Ac
open Mesh ArchGrid Filter

private lemma collect
    {H : Type} [Group H] {q : Gears} {x : Chip} {C D : CubeChart H q.g}
    {m : Micro} {ℓ ε η δ α s : ℝ}
    (win : Window q x C D m ℓ ε η δ α) (he : η ≤ ε)
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {I : Type} (v : I → L) {g : I → H} (hg : ∀ i, g i ∈ C.cube ℓ)
    (hs : 0 ≤ s)
    (tile : ∀ {J : Type} (p : J → I) (a : H), (∀ j, a*g (p j) ∈ D.cube (spot m)) →
      ∃ y, rk y ≤ (1+η) * factor q x m (spot m) * s ∧
        ∀ j, gap (v (p j)) y ≤ η*s) :
    ∃ y, rk y ≤ (1+ε) * factor q x m ℓ * s ∧ ∀ i, gap (v i) y ≤ ε*s := by
  obtain ⟨n,o,cost,cover⟩ := win.cover
  let J r := {i // (o r)⁻¹ * g i ∈ D.cube (spot m)}
  choose y hy good using fun r => tile (fun i : J r => i.val) _ (fun i => i.property)
  refine ⟨Finset.univ.sup y,?_,fun i => ?_⟩
  · have step (t : Finset (Fin n)) :
        rk (t.sup y) ≤ t.card * ((1+η) * factor q x m (spot m) * s) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert r t h ih =>
        rw [Finset.sup_insert,Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
        linarith [hy r,rk_sup_add_rk_inf (y r) (t.sup y), rk_nonneg (y r ⊓ t.sup y)]
    refine (step _).trans ?_
    rw [Finset.card_univ,Fintype.card_fin,← mul_assoc]
    exact mul_le_mul_of_nonneg_right cost hs
  · obtain ⟨r,hr⟩ := cover _ (hg i)
    exact (gap_anti_right (Finset.le_sup (f := y) (Finset.mem_univ r)) _).trans
      ((good r ⟨i,hr⟩).trans (mul_le_mul_of_nonneg_right he hs))

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {f : Fleet R p}

private theorem upper_step {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {x : Chip} {m : Micro} {ε η δ α β ℓ : ℝ} (hd : 0 < α) (he : η ≤ ε)
    (win : Window (f.gears S.chassis) x (S.chartAt x.style) S.chart m ℓ ε η δ α)
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] {D : Vox R p C}
    (air : D.OnAir S.chassis x m)
    (arch : f.ArchEst S x m ℓ 1 D)
    (mar : D.Marquee S.chassis x m (f.gears S.chassis) ε α)
    (small : D.Marquee S.chassis x m (f.gears S.chassis) η β) :
    f.Shade S x m ℓ ε δ D := by
  let q := f.gears S.chassis
  have cal {l : m.Leaf} {g h} {T U : S.chassis.Songs p m l} (hp : RealPair S x ℓ g h T U) :=
    air.caliber hp.input_left hp.input_right
  constructor
  · intro t _ g T hm hp s
    apply collect win he _ hm (t.quota_pos m s).le
    intro J p a r
    exact small.coverChip t (spot_side m)
      (z := fun i => coord q x m S.chart (a * g (p i)))
      (T := fun i => T (p i))
      (fun i => win.bound _ (r i))
      (fun i j l hl => cal (hp _ _ l hl))
      (fun i j l hl => arch.gentle (hp _ _ l hl) a (r i) (r j)) s
  · intro _ _ g T hp s
    refine collect win he _ (fun i => (hp i i).left) (by positivity) ?_
    intro J p a r
    exact small.coverLeaf (spot_side m)
      (z := fun i => coord q x m S.chart (a * g (p i)))
      (T := fun i => T (p i))
      (fun i => win.bound _ (r i))
      (fun i j => cal (hp _ _))
      (fun i j => arch.gentle (hp _ _) a (r i) (r j)) s
  · intro t g h T U hp d
    by_cases hne : ∃ l, l ∈ t.leaves m
    · obtain ⟨l,hl⟩ := hne
      obtain ⟨a,r,b,e⟩ := win.close g (hp l hl).left h (hp l hl).right d
      exact mar.chip t e (fun _ h => cal (hp _ h)) (fun _ h => arch.gentle (hp _ h) a r b)
    · exact mar.chip t (z := 0) (Z := 0) (by simpa using hd.le)
        (fun _ hl => False.elim (hne ⟨_,hl⟩)) (fun _ hl => False.elim (hne ⟨_,hl⟩))
  · intro _ g h _ _ hp d
    obtain ⟨a,r,b,e⟩ := win.close g hp.left h hp.right d
    exact mar.leaf e (cal hp) (arch.gentle hp a r b)
  · intro hs t T U ho hp
    apply mar.chip t (z := 0) (Z := 0) (by simpa using hd.le)
    · rintro (_|w) hl
      · obtain ⟨e,v⟩ := ho ((t.scanner m).mp hl)
        rw [← e]
        exact air.caliber v v
      · obtain ⟨_,_,p⟩ := hp w hl
        exact cal p
    · rintro (_|w) hl
      · rw [(ho ((t.scanner m).mp hl)).1]
        intro _ r
        rw [dist_self]
        apply add_nonneg _ (by positivity)
        cases r <;> simp [detail]
      · obtain ⟨_,_,p⟩ := hp w hl
        exact arch.worker hs p
  · intro hs _ _ _ _ _ hp
    exact mar.leaf (by simpa using hd.le) (cal hp) (arch.worker hs hp)

public theorem shutters_of [VelocityKit.{0}] [ResidueKit.{0}] [BT.AptAPI.{0}] [DeskAPI]
    (rig : f.Rigorous) (feedback : f.Feedback) (arch : f.ArchLaw)
    (mar : f.Marquee) (pan : PanoramaAPI) : f.Shutters where
  upper S hS x ε he := by
    let η := min (ε/3) 1
    have hp : 0 < η := by unfold η; positivity
    have h₁ : η ≤ ε/3 := min_le_left ..
    have h₂ : η ≤ 1 := min_le_right ..
    have hb : (1+η)^2 ≤ 1+ε := by nlinarith
    obtain ⟨α,ha,v⟩ := mar S.chassis x ε he
    obtain ⟨β,_,w⟩ := mar S.chassis x η hp
    obtain ⟨δ,hd,r⟩ := windows (f.gears S.chassis) x (hS.coupled x.style) hp hb ha
    refine ⟨δ,hd,?_⟩
    filter_upwards [r,v,w,feedback S.chassis x,arch S hS x one_pos] with m r v w air arch
    intro ℓ hl _ _ _ _ _ _ _ _ _ h
    exact upper_step ha (by linarith) (r ℓ hl) (air h) (arch _ h hl) (v h) (w h)
  lower S hS x _ he := by
    obtain ⟨μ,hμ,_,_,k,hk,b⟩ := lamp pan rig feedback arch S hS x Empty he
    refine ⟨μ,hμ,k,hk,?_⟩
    intro B hB
    filter_upwards [b hB] with m c
    intro ℓ hl
    exact ⟨(c hl).1,fun h => ((c hl).2 h).2 inferInstance⟩
  osc S hS x I _ _ _ he := by
    obtain ⟨μ,hμ,a,ha,k,hk,b⟩ := lamp pan rig feedback arch S hS x I he
    refine ⟨μ,hμ,a,ha,k,hk,?_⟩
    intro B hB
    filter_upwards [b hB] with m c
    intro ℓ hl
    exact ⟨(c hl).1,fun h => ((c hl).2 h).1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
