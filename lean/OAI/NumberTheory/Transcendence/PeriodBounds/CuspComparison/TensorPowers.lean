module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Approximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostCertificate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.TensorPowers
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BandGauges
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Horn

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Lamp SurfaceMetric Stamp Noon Filter
open SweepEstimates SweepEstimates.Wind
open scoped UpperHalfPlane Alphabet

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
variable {X Y : Type} [Alphabet X] [Alphabet Y]
variable {R : LevelThreeModel} (hc : Coast R.g R.p)

public abbrev Voice (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (B : Reel F.sea.Reg) (X : Type) [Alphabet X] :=
  F.room (F.old X ◇ B)

variable {B C : Reel F.sea.Reg}

-- Like Torch `travel`, for abutting spectators of any kind. Inline iso as there;
-- mk' as in HodgeBounds.StopsProof.
def transposer (B : Reel F.sea.Reg) : Equiv.Perm X →* (Voice F B X ≃ᵢ Voice F B X) :=
  MonoidHom.mk'
  (fun e => {
    toFun := run (F.oldMap e ⨷ idG)
    invFun := run (invG (F.oldMap e ⨷ idG))
    left_inv := run_inv _
    right_inv := run_inv' _
    isometry_toFun := isometry_run _
  })
  (fun e f => IsometryEquiv.ext fun a => by
    change run (F.oldMap (e*f) ⨷ idG) a =
      run (F.oldMap e ⨷ idG) (run (F.oldMap f ⨷ idG) a)
    have h : F.oldMap (e*f) = F.oldMap f ⨟ F.oldMap e := F.umber.wrap.map_trans f e
    rw [← run_seq, par_seq_par, seq_id, h])

public def heard (B : Reel F.sea.Reg) (ρ : deck R.p →* Equiv.Perm X) :=
  (transposer F B).comp ρ

public lemma heard_apply (ρ : deck R.p →* Equiv.Perm X) (γ) (a : Voice F B X) :
    heard F B ρ γ a = run (F.oldMap (ρ γ) ⨷ idG) a := by rfl

-- Finite range as in HodgeBounds.Fee.DepositProof
public lemma mark (B : Reel F.sea.Reg) (ρ : deck R.p →* Equiv.Perm X) :
    Mark (heard F B ρ) := by
  constructor
  · have h := (Set.finite_range (transposer F B (X := X))).subset
      (Set.range_comp_subset_range ρ (transposer F B))
    exact h
  · intro γ
    exact PreservesInterpolation.wMap_run (self := Reel.instPreservesInterpolationRep (X := F.sea.Lake)) (F.oldMap (ρ γ) ⨷ idG)

public lemma spectator [ArenaPricing] (y : F.room B) (ρ : deck R.p →* Equiv.Perm X) :
    let enter := fun x : F.A X => F.R.embed x ⊠ y
    Isometry enter ∧ WMap enter ∧
    ∀ γ x, enter (F.A.monodromy ρ γ x) = heard F B ρ γ (enter x) := by
  have wp := PreservesInterpolation.wMap_pack (self := Reel.instPreservesInterpolationRep (X := F.sea.Lake))
    (A := F.old X) (B := B)
  refine ⟨(isometry_pack_right y).comp F.R.toRecord.isometry_embed,
    (StateCross.wMap_right wp y).comp F.R.wMap_embed, fun γ x => ?_⟩
  beta_reduce
  rw [ArenaPricing.monodromy, F.R.embed_run, heard_apply, run_par, run_id]

def Sounds (ρ : deck R.p →* Equiv.Perm X) (g : ℍ → F.A X)
    (K : Set ℍ) (J ε : ℝ) (y : F.room B) (song : ℍ → Voice F B X) :=
  (Expo.shore R.g hc).Tame (heard F B ρ) song ∧
  (Expo.shore R.g hc).cash song ≤ J ∧
  ∀ z ∈ K, dist (F.R.embed (g z) ⊠ y) (song z) ^ 2 ≤ ε

/-- At cost J, square error ε on K, after adjoining spectators:
cheap finite-monodromy comparison with g, via v. -/
def Voices (ρ : deck R.p →* Equiv.Perm X) (g : ℍ → F.A X)
    (K : Set ℍ) (J ε : ℝ) (v : Pack F X) :=
  Sounds F hc ρ g K J ε v.y v.song

variable {F hc} {ρ : deck R.p →* Equiv.Perm X} {σ : deck R.p →* Equiv.Perm Y}
variable {g : ℍ → F.A X} {f : ℍ → F.A Y}
variable {K : Set ℍ} {J J' ε ε' : ℝ}

section
variable [Press]

/-- Voice by recoding a comparison field through a room isometry. -/
lemma voices (y : F.room B) (i : C ⇝ F.old X ◇ B)
    {τ : Stamp.Rep (deck R.p) (F.room C)} {v : ℍ → F.room C}
    (t : (Expo.shore R.g hc).Tame τ v) (c : (Expo.shore R.g hc).cash v ≤ J)
    (int : ∀ γ a, run i (τ γ a) = heard F B ρ γ (run i a))
    (d : ∀ z ∈ K, dist (F.R.embed (g z) ⊠ y) (run i (v z)) ^ 2 ≤ ε) :
    Voices F hc ρ g K J ε ⟨B,y,fun z => run i (v z)⟩ := by
  have s := Press.scale _ (PreservesInterpolation.wMap_run (self := Reel.instPreservesInterpolationRep (X := F.sea.Lake)) i) zero_lt_one
    (fun _ _ => by rw [dist_run, one_mul])
  obtain ⟨t',e⟩ := s.expo (mark F B ρ) t (fun _ γ => int γ _)
  simp only [one_pow, one_mul] at e
  exact ⟨t',e.le.trans c,d⟩

lemma Voices.run_map {v : Pack F X} (h : Voices F hc ρ g K J ε v)
    (e : X ≃ Y) (int : ∀ γ x, e (ρ γ x) = σ γ (e x)) :
    Voices F hc σ (fun z => run e (g z)) K J ε (v.map e) := by
  obtain ⟨B,y,v⟩ := v
  change Sounds _ _ _ _ _ _ _ y v at h
  obtain ⟨t,c,d⟩ := h
  refine voices y (F.oldMap e ⨷ idG) t c (fun γ a => ?_) (fun z hz => ?_)
  · have p : F.oldMap (ρ γ) ⨟ F.oldMap e = F.oldMap e ⨟ F.oldMap (σ γ) := calc
      _ = F.umber.wrap.map ((ρ γ).trans e) := (F.umber.wrap.map_trans _ _).symm
      _ = _ := (Equiv.ext (int γ) : (ρ γ).trans e = e.trans (σ γ)) ▸ F.umber.wrap.map_trans _ _
    rw [heard_apply, heard_apply, ← run_seq, ← run_seq, par_seq_par, par_seq_par, p]
  · rw [F.R.embed_run, ← run_id y, ← run_par, dist_run]
    exact d _ hz

-- Circuit naturality and room TC processing.
set_option maxHeartbeats 400000 in
lemma Voices.pair {v : Pack F X} {u : Pack F Y} (h : Voices F hc ρ g K J ε v)
    (l : Voices F hc σ f K J' ε' u) :
    ∃ π : deck R.p →* Equiv.Perm (X × Y), (∀ γ, π γ = (ρ γ).prodCongr (σ γ)) ∧
      Voices F hc π (fun z => g z ⊠ f z) K (J+J') (ε+ε') (v.pair u) := by
  obtain ⟨B,y,v⟩ := v
  obtain ⟨C,x,u⟩ := u
  change Sounds _ _ _ _ _ _ _ y v at h
  change Sounds _ _ _ _ _ _ _ x u at l
  obtain ⟨t,c,d⟩ := h
  obtain ⟨r,c',d'⟩ := l
  let zip : (F.old X ◇ B) ◇ F.old Y ◇ C ⇝ F.old (X × Y) ◇ B ◇ C :=
    weaveG ⨟ F.oldZip X Y ⨷ idG
  let i (a : Voice F B X) (b : Voice F C Y) := run zip (a ⊠ b)
  have wet := Reel.instPreservesInterpolationRep (X := F.sea.Lake)
  have p := Press.pair i
    (StateCross.wMap_post (PreservesInterpolation.wMap_pack (self := wet)) (PreservesInterpolation.wMap_run (self := wet) zip))
    (fun _ _ _ _ => by rw [dist_run,sq_pack])
  -- Product action as in StateSpace.Beta.MenuProof
  let := MulAction.compHom X ρ
  let := MulAction.compHom Y σ
  let π := MulAction.toPermHom (deck R.p) (X × Y)
  have eq (γ) : π γ = (ρ γ).prodCongr (σ γ) := by ext <;> rfl
  have sq (a b) : Square₂ (heard F B ρ) (heard F C σ) (heard F (B ◇ C) π) i a b := by
    intro γ
    rw [heard_apply, heard_apply, heard_apply]
    unfold i zip
    rw [eq, ← run_seq, Circuit.seq_assoc weaveG, par_seq_par, seq_id]
    have q : F.oldZip X Y ⨟ F.oldMap ((ρ γ).prodCongr (σ γ)) =
        F.oldMap (ρ γ) ⨷ F.oldMap (σ γ) ⨟ F.oldZip X Y := F.umber.wrap.map_par ..
    rw [q]
    -- weave naturality as in MetricCompletion.Turn
    unfold weaveG wakeG
    show (_ : F.room _) = _
    circuit
  obtain ⟨t',e⟩ := p.expo (mark F (B ◇ C) π) t r (fun _ => sq _ _)
  refine ⟨π,eq,?_⟩
  change Sounds F hc π _ K (J+J') (ε+ε') (y ⊠ x) (fun z => i (v z) (u z))
  refine ⟨t',e.le.trans (add_le_add c c'),fun z hz => ?_⟩
  have a : F.R.embed (g z ⊠ f z) ⊠ y ⊠ x =
      run zip ((F.R.embed (g z) ⊠ y) ⊠ F.R.embed (f z) ⊠ x) := by
    rw [F.R.embed_pack]
    unfold zip weaveG wakeG
    circuit
  unfold i
  rw [a, dist_run, sq_pack]
  exact add_le_add (d z hz) (d' z hz)

end

/-! ## Copy the voice to each pair -/

variable {n : ℕ} {a : ComplexState F.A .unit Unit}

-- Note `J` and `ε` here are unit costs, not total
abbrev script (R : LevelThreeModel) (I : Type) [Finite I] (n : ℕ) :
    deck R.p →* Equiv.Perm (PeriodBounds.box (I × Bool) n) :=
  (R.mon_rep I).labels (.radius n)

def ShearRoutes (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (hc : Coast R.g R.p) (n : ℕ) (a : ComplexState F.A .unit Unit)
    (K : Set ℍ) (J ε : ℝ) (I : Type) [Finite I] :=
  Voices F hc (script R I n) (fun z => (constellation I a z).rho n)
    K (Nat.card I * J) (Nat.card I * ε)

variable {I I' : Type} [Finite I] [Finite I']

def plane (x : PeriodBounds.box (I × Bool) n) (i : I) : ThetaGates.Plane (Word (.radius n)) :=
  fun b => x (i,b)

omit [OriginalSpaceLaws] in
lemma planes [StateCosts] (γ : deck R.p) (x : PeriodBounds.box (I × Bool) n) (i : I) :
    plane (script R I n γ x) i =
      ThetaGates.LPerm _ (R.gamma.symm γ).val (plane x i) := by
  let := Fintype.ofFinite I
  erw [script, StateCosts.labels]
  exact (op_plane _ _ _ _ _).symm

omit [OriginalSpaceLaws] [Finite I] in
lemma plane_ext {x y : PeriodBounds.box (I × Bool) n} (h : ∀ i, plane x i = plane y i) : x = y := by
  funext ⟨i,b⟩
  exact congrFun (h i) b

section
variable [Press] [StateSpace.TensorFacts] [StateCosts]

lemma ShearRoutes.rename {v : Pack F (labels n I)} (h : ShearRoutes F hc n a K J ε I v) (e : I ≃ I') :
    ShearRoutes F hc n a K J ε I' (v.map (renamed n e)) := by
  let p := renamed n e
  have key (z) : (constellation I' a z).rho n = run p ((constellation I a z).rho n) := by
    have k : constellation I' a z = (constellation I a z).creindex e :=
      (StateSpace.creindex_cfamily e (fun _ => eclipse a z)).symm
    rw [k, StateSpace.creindex, StateSpace.rho_reindex]
    rfl
  unfold ShearRoutes at *
  simp_rw [key, ← Nat.card_congr e]
  refine h.run_map _ fun γ x => ?_
  apply p.symm.injective
  rw [p.symm_apply_apply]
  refine plane_ext fun i => ?_
  have pb (y) : plane (p.symm y) i = plane y (e i) := rfl
  rw [pb, planes, planes, ← pb, p.symm_apply_apply]

lemma ShearRoutes.tensor {v : Pack F (labels n I)} {u : Pack F (labels n I')}
    (h : ShearRoutes F hc n a K J ε I v) (l : ShearRoutes F hc n a K J ε I' u) :
    ShearRoutes F hc n a K J ε (I ⊕ I') ((v.pair u).map (linked n I I')) := by
  let p := linked n I I'
  have key (z) : (constellation (I ⊕ I') a z).rho n =
      run p ((constellation I a z).rho n ⊠ (constellation I' a z).rho n) := by
    unfold constellation
    erw [StateSpace.cfamily_sum, StateSpace.ctensor, StateSpace.rho_reindex, StateSpace.rho_tensor, DigitBand.stitch, ← run_seq]
    rfl
  unfold ShearRoutes at *
  simp_rw [key, Nat.card_sum, Nat.cast_add, add_mul]
  obtain ⟨π,e,m⟩ := h.pair l
  refine m.run_map p fun γ x => ?_
  apply p.symm.injective
  rw [p.symm_apply_apply, e]
  refine Prod.ext (plane_ext fun i => ?_) (plane_ext fun i => ?_)
  · have pb (y) : plane (p.symm y).1 i = plane y (.inl i) := rfl
    rw [pb, planes, ← pb, p.symm_apply_apply]
    exact planes γ _ i
  · have pb (y) : plane (p.symm y).2 i = plane y (.inr i) := rfl
    rw [pb, planes, ← pb, p.symm_apply_apply]
    exact planes γ _ i

lemma ShearRoutes.power {q : Pack F (labels n Unit)} (h : ShearRoutes F hc n a K J ε Unit q)
    {v : Pack F (labels n I)} (pw : Power q v) : ShearRoutes F hc n a K J ε I v := by
  induction pw with
  | unit => exact h
  | rename e _ ih => exact ih.rename e
  | tensor _ _ i k => exact i.tensor k

end

/-! ## Single copy -/

section
open ThetaGates
variable [Press] [StateSpace.TensorFacts] [StateCosts]
variable {t : ℝ} {l : Level} [Alphabet l.S] [Alphabet l.A]
variable [F.Admit Bool]

lemma one {j P} (e : labels n Unit ≃ l.S) (he : DigitCoordinates P l (.radius n) e)
    (sail : FieldTransportData F l j) {r b₀} {s : Start F l j r b₀ t J} {p : Landing hc s} (hp' : DescendedField p)
    (approx : ∀ z ∈ K, dist (psi p z) (stage F l e (plume a z n)) ^ 2 ≤ ε) :
    ShearRoutes F hc n a K (J+1/F.k) ε Unit (SweepEstimates.Wind.single F l (psi p) e) := by
  let ρ : deck R.p →* Equiv.Perm l.S :=
    (LPerm _).comp <| ((CongruenceSubgroup.Gamma 3).subtype).comp R.gamma.symm.toMonoidHom
  let y := F.tile Bool 1 1
  let b := F.beam l.A 0
  have v : Voices F hc ρ (fun z => run e (plume a z n)) K (J+1/F.k) ε
      ⟨_, y ⊠ b, fun z => run assocG (psi p z)⟩ := by
    refine voices (y ⊠ b) assocG hp'.tame hp'.budget (fun γ x => ?_) (fun z hz => ?_)
    · have tγ : tiller F l R γ x = run (shuffle F l (ρ γ)) x :=
        sail.switch.transport_eq _ x
      rw [tγ, heard_apply]
      unfold shuffle
      have q (g : F.old l.S ⇝ F.old l.S) :
          ((g ⨷ (idG : F.fresh Bool ⇝ _)) ⨷ (idG : F.old l.A ⇝ _)) ⨟ assocG =
            assocG ⨟ g ⨷ idG := by circuit
      erw [← run_seq, ← run_seq, q]
    · rw [← run_assoc, dist_run, dist_comm]
      exact approx z hz
  have k (z) : (constellation Unit a z).rho n = run e.symm (run e (plume a z n)) := by
    rw [constellation, StateSpace.cfamily_unit]
    symm
    exact run_inv e (plume a z n)
  unfold ShearRoutes
  simp only [k, Nat.card_unique, Nat.cast_one, one_mul]
  refine v.run_map _ (fun γ x => ?_)
  apply e.injective
  erw [e.apply_symm_apply, script, StateCosts.labels, LevelThreeModel.mon, ← he.op, e.apply_symm_apply]
  rfl

end
end

public theorem tensorPowers_holds [Press] [StateSpace.TensorFacts] [ArenaPricing]
    [StateCosts] : WoodwindClaim where
  exists_power F _ _ _ p₀ I _ _ := by
    let := Fintype.ofFinite I
    refine Fintype.induction_empty_option
      (P := fun T _ => Nonempty T → ∃ q : Pack F (labels _ T), Power p₀ q)
      (fun U V _ e ih ne => by
        have : Finite U := Finite.of_equiv _ e.symm
        obtain ⟨_,h⟩ := ih (ne.map e.symm)
        exact ⟨_,h.rename e⟩)
      (fun ne => isEmptyElim ne.some)
      ?_ I inferInstance
    intro T _ ih _
    cases isEmpty_or_nonempty T with
    | inl h₀ => exact ⟨_,.rename (Equiv.ofUnique Unit _) .unit⟩
    | inr h₁ =>
      obtain ⟨_,h⟩ := ih h₁
      exact ⟨_,(h.tensor .unit).rename (Equiv.optionEquivSumPUnit T).symm⟩
  repeat_pack F _ _ _ n _ _ _ _ _ e he _ sail R _ _ _ _ _ _ _ land _ _ _ close I _ q pw := by
    obtain ⟨t,c,d⟩ := (one e he sail land close).power pw
    have sp := spectator F q.y (script R I n)
    exact ⟨⟨_,sp.1,sp.2.1,heard_apply F _,sp.2.2,t⟩,c,d⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Horn

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open Lamp Horn Noon Filter

public theorem Dawn.of_prerequisites [Stamp.Press] [StateSpace.TensorFacts] [ArenaPricing]
    [StateCosts] [CuspTransport] [Pipes] [HodgeEstimate] : Dawn where
  rehearsed S f m v h s R hc I _ _ := by
    obtain ⟨C,d,scores⟩ := HodgeEstimate.songs
    obtain ⟨H,g,pos⟩ := HodgeEstimate.slow d
    obtain ⟨M,hM,budget⟩ := HodgeEstimate.budget C d H g
    have nc : (0:ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos
    refine ⟨Nat.card I * M, mul_pos nc hM, fun K hK ε hε => ?_⟩
    have hd : (1:ℝ) ≤ Digit.val := by exact_mod_cast Digit.prime.one_lt.le
    filter_upwards [HodgeEstimate.performs S f m v h s _ (g.1.comp h.grows)
      _ hd _ hK _ (div_pos hε nc), h.grows.eventually budget,
      h.grows.eventually (eventually_ge_atTop 1)] with i hu cash hk
    obtain ⟨P,rd,hp⟩ := Pipes.pitch hk
    filter_upwards [hu, Pipes.reach S.chosen rd] with n u reach
    obtain ⟨l,r⟩ := reach n
    obtain ⟨e,he⟩ := (Pipes.chord r).2.2
    obtain ⟨_,_,_,_⟩ := CuspTransport.alphabets l r.powered
    have := CuspTransport.bit (S.fuel i)
    have deliver := scores.pay _ (pos (S.k i)) (S.fuel i) l 0 r.powered
    obtain ⟨⟨r',q,-⟩,h⟩ := deliver.2 R hc ThetaGates.base l.half
    obtain ⟨s,p,-,hp'⟩ := h r' q
    have approx := u _ hp _ r _ he _ _ _ _ _ _ s p hp'
    have wind := tensorPowers_holds
    obtain ⟨_,pw⟩ := wind.exists_power (S.fuel i) (SweepEstimates.Wind.single _ l (psi p) e) I
    obtain ⟨⟨_,forms⟩,c,d⟩ := wind.repeat_pack (S.fuel i) e he deliver.1 hp' approx pw
    refine ⟨forms.chorus, c.trans ?_, fun z hz => (d z hz).trans ?_⟩
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left cash nc.le
    · rw [← mul_assoc, mul_div_cancel₀ _ nc.ne']

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
