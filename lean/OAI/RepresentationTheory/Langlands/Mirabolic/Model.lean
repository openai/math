module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Stage
import OAI.NumberTheory.Langlands.SmRep.IsCoinv

/-!
# Mirabolic submodel containing tests
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

open Filter Set _root_.Topology
open scoped Matrix

namespace Model

variable (π : SmRep (mirab (n+1) K))

abbrev col : Col n K →ₜ* mirab (n+1) K :=
  ⟨mirabColumn, continuous_mirabColumn⟩

abbrev push : mirab n K →ₜ* mirab (n+1) K := mirP (Nat.le_succ n)

lemma decomp (p : mirab (n+1) K) :
    ∃ (x : Col n K) (g : MGL n K), p = col x * mirabLift g :=
  ⟨_,_,Subtype.ext (mirab_decomp p).symm⟩

lemma commute (g : MGL n K) (x : Col n K) :
    mirabLift g * col x =
      col (Multiplicative.ofAdd (g.val *ᵥ x.toAdd)) * mirabLift g :=
  Subtype.ext (embedUL_mul_column ..)

/-- Whittaker equivariance on P-representation. -/
def IsWh (π : SmRep (mirab n K)) (ψ : AddCharacter K) (L : π →ₗ[ℂ] ℂ) :=
  ∀ (p : mirab n K), p.val ∈ unip n K →
    ∀ v, L (π.ρ p v) = ψ (simpleSum p.val) * L v

variable {π}

lemma IsWh.sees {L} (h : IsWh π ψ L) :
    Sees (π.pull col) ψ (eLast n K) L := by
  intro x v
  change L (π.ρ (col x) _) = _
  rw [h _ (column_mem_unip x.toAdd), show (col x).val = column _ from rfl,
    simpleSum_column, wave]

lemma move (g : MGL n K) {r L} (h : Sees (π.pull col) ψ r L) :
    Sees (π.pull col) ψ (act r g) (L.comp (π.ρ (mirabLift g))) :=
  sees_move _ g _ (fun x v => by
    change π.ρ _ (π.ρ (col x) v) = π.ρ (col _) (π.ρ _ v)
    rw [← π.ρ_mul, commute, π.ρ_mul]) h

def atE (ψ : AddCharacter K) : Col n K →ₜ* ℂˣ where
  toFun x := Circle.toUnits (ψ (eLast n K ⬝ᵥ x.toAdd))
  map_one' := by simp
  map_mul' _ _ := by simp [dotProduct_add]
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (continuous_subtype_val.comp (ψ.continuous.comp
      (continuous_const.dotProduct (continuous_id (X := Fin n → K)))))

variable {L : π →ₗ[ℂ] ℂ} {W : SmRep (mirab n K)} {q : π →ₗ[ℂ] W}
    {l : W →ₗ[ℂ] ℂ}

structure Fiber (π : SmRep (mirab (n+1) K)) (ψ : AddCharacter K)
    (W : SmRep (mirab n K)) (q : π →ₗ[ℂ] W) : Prop where
  coinv : π.IsCoinv col (atE ψ) q
  equiv (p : mirab n K) (v) : q (π.ρ (mirabLift p.val) v) = W.ρ p (q v)

lemma fiber_exists (h : IsWh π ψ L) (hne : L ≠ 0) :
    ∃ W q, Fiber π ψ W q ∧ ∃ l ≠ 0, IsWh W ψ l ∧ ∀ v, L v = l (q v) := by
  let W := π.coinv col (atE ψ) push
  let f := π.coinvProj col (atE ψ) push
  let q : π →ₗ[ℂ] W := f.toLinearMap
  have hnorm : SmRep.Normalizes col (atE ψ) (push (n := n)) := by
    intro p x
    refine ⟨_, commute p.val x, Units.ext ?_⟩
    change (ψ (eLast n K ⬝ᵥ x.toAdd) : ℂ) =
      (ψ (eLast n K ⬝ᵥ (p.val.val *ᵥ x.toAdd)) : ℂ)
    rw [Matrix.dotProduct_mulVec]
    change _ = (ψ (lastRow p.val ⬝ᵥ _) : ℂ)
    rw [mem_mirab.mp p.property]
  have hf : Fiber π ψ W q := ⟨π.coinv_isCoinv hnorm, f.comm⟩
  obtain ⟨l,e⟩ := hf.coinv.factor L h.sees
  refine ⟨W,q,hf,l, fun hz => hne (LinearMap.ext fun v => by simp [← e, hz]), ?_, fun v => (e v).symm⟩
  intro p hp w
  obtain ⟨v,rfl⟩ := hf.coinv.surjective w
  rw [← hf.equiv, e, h _ ((embedUL_mem_unip ..).mpr hp), e,
    coe_mirabLift, simpleSum_embedUL]

/-- Fiber over the last row of g, identified with W. -/
def fwd (π : SmRep (mirab (n+1) K)) (q : π →ₗ[ℂ] W) (g : MGL n K) : π →ₗ[ℂ] W :=
  q.comp (π.ρ (mirabLift g))

def silent (π : SmRep (mirab (n+1) K)) (ψ : AddCharacter K) (v : π) : Prop :=
  ∀ L, Sees (π.pull col) ψ 0 L → L v = 0

namespace Fiber

variable (h : Fiber π ψ W q)
include h

lemma map_col (g : MGL n K) (x : Col n K) (v : π) :
    fwd π q g (π.ρ (col x) v) = wave ψ x (lastRow g) • fwd π q g v := by
  change q (π.ρ _ _) = _
  rw [← π.ρ_mul, commute, π.ρ_mul, h.coinv.apply_ρ]
  rw [wave, lastRow, ← Matrix.dotProduct_mulVec]
  rfl

lemma map_mirab (p : mirab n K) (g : MGL n K) (v : π) :
    fwd π q (p.val * g) v = W.ρ p (fwd π q g v) := by
  rw [fwd, LinearMap.comp_apply, map_mul, π.ρ_mul, h.equiv]; rfl

/-- Lift a subrepresentation of the e fiber, imposing zero at zero. -/
def liftSub (s : W.Sub) : π.Sub where
  toSubmodule := {
    carrier := {v | silent π ψ v ∧ ∀ g, fwd π q g v ∈ s}
    add_mem' := by
      rintro v w ⟨bv,v⟩ ⟨bw,w⟩
      exact ⟨fun L h => by rw [map_add,bv _ h,bw _ h,zero_add],
        fun g => by rw [map_add]; exact s.add_mem (v _) (w _)⟩
    zero_mem' := ⟨fun _ _ => map_zero _, fun _ => by rw [map_zero]; exact s.zero_mem⟩
    smul_mem' := by
      rintro c v ⟨b,e⟩
      exact ⟨fun L h => by rw [map_smul,b _ h,smul_zero],
        fun g => by rw [map_smul]; exact s.smul_mem _ (e _)⟩
  }
  stable := by
    rintro p v ⟨b,e⟩
    obtain ⟨x,g,rfl⟩ := decomp p
    rw [π.ρ_mul]
    constructor
    · intro L hl
      change L ((π.pull col).ρ x _) = _
      have hm := move g hl
      rw [act, Matrix.zero_vecMul] at hm
      have hz : L (π.ρ (mirabLift g) v) = 0 := b _ hm
      rw [hl, hz, mul_zero]
    · intro k
      rw [h.map_col, fwd, LinearMap.comp_apply, ← π.ρ_mul, ← map_mul]
      exact s.smul_mem _ (e (k*g))

variable [LocalFld K] [IsUltrametricDist K]

lemma ker [Geometry K] (hψ : ψ ≠ 1) (v : π) (hb : silent π ψ v)
    (hz : ∀ g, fwd π q g v = 0) : v = 0 := by
  refine seen_ext (π.pull col) hψ (fun r L hl => ?_)
  rw [map_zero]
  by_cases hr : r = 0
  · exact hb L (hr ▸ hl)
  obtain ⟨g,rfl⟩ := Geometry.hit r hr
  have hm := move g⁻¹ hl
  rw [act, ← lastRow_mul, mul_inv_cancel, lastRow_one] at hm
  have t := h.coinv.eq_zero (x := π.ρ (mirabLift g) v) (hz g) _ hm
  rwa [LinearMap.comp_apply, ← π.ρ_mul, ← map_mul,
    inv_mul_cancel, map_one, π.ρ_one] at t

lemma map_cut (hψ : ψ ≠ 1) (φ : tests n K) (g : MGL n K) (v : π) :
    fwd π q g (cut (π.pull col) hψ φ v) = φ.val (lastRow g) • fwd π q g v := by
  by_contra hn
  obtain ⟨k,e⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr hn)
  apply zero_ne_one (α := ℂ)
  rw [map_sub, map_smul, smul_eq_mul] at e
  have hm : Sees (π.pull col) ψ (lastRow g) (k.comp (fwd π q g)) := by
    intro x v
    change k (fwd π q g (π.ρ (col x) v)) = _
    rw [h.map_col,map_smul]; rfl
  exact (sub_eq_zero.mpr (cut_seen _ hψ φ v hm)).symm.trans e

lemma glue (hψ : ψ ≠ 1) (P : MGL n K → W → Prop) {C : Set (Row n K)}
    (hc : IsCompact C) (h0 : 0 ∉ C) (hp : ∀ g, lastRow g ∉ C → P g 0)
    (hl : ∀ r ∈ C, ∃ U ∈ 𝓝 r, ∃ v, ∀ g, lastRow g ∈ U → P g (fwd π q g v)) :
    ∃ v, silent π ψ v ∧ ∀ g, P g (fwd π q g v) := by
  let Q (s) := IsCompact s ∧ 0 ∉ s ∧ ∃ v, ∀ g, lastRow g ∈ s → P g (fwd π q g v)
  have he : Q ∅ := ⟨isCompact_empty, by simp, 0, by simp⟩
  have hu : ∀ ⦃s t⦄, IsClopen s → IsClopen t → Q s → Q t → Q (s ∪ t) := by
    rintro s t hs ht ⟨a,ns,v,hv⟩ ⟨b,nt,w,hw⟩
    refine ⟨a.union b, by simpa using And.intro ns nt,
      cut (π.pull col) hψ (testUnit a hs.isOpen) (v-w) + w, fun g hg => ?_⟩
    rw [map_add, h.map_cut]
    by_cases e : lastRow g ∈ s
    · simpa [testUnit,e] using hv g e
    · simpa [testUnit,e] using hw g (hg.resolve_left e)
  have hll : ∀ r ∈ C, ∃ s, IsClopen s ∧ r ∈ s ∧ Q s := by
    intro r hr
    obtain ⟨U,hU,v,hv⟩ := hl r hr
    have ne : r ≠ 0 := by rintro rfl; contradiction
    obtain ⟨s,a,b,x,t⟩ := get_clopen (inter_mem hU (compl_singleton_mem_nhds ne))
    exact ⟨s,b,x,a,fun h => (t h).2 rfl,v,fun g h => hv _ (t h).1⟩
  obtain ⟨s,hs,hsu,a,b,v,hv⟩ := clopen_glue hc Q he hu hll
  refine ⟨cut (π.pull col) hψ (testUnit a hs.isOpen) v, ?_, ?_⟩
  · intro L hl
    rw [cut_seen _ hψ _ _ hl]
    simp [testUnit,b]
  · intro g
    rw [h.map_cut]
    by_cases hg : lastRow g ∈ s
    · simpa [testUnit,hg] using hv g hg
    · simpa [testUnit,hg] using hp g (fun hr => hg (hsu hr))

end Fiber

variable [LocalFld K] [IsUltrametricDist K]

/-- A submodel, separated by Whittaker coefficients on GL(n), and
containing the compact ones. -/
structure Full (π : SmRep (mirab (n+1) K)) (ψ : AddCharacter K)
    (L : π →ₗ[ℂ] ℂ) (s : π.Sub) : Prop where
  sep (v) : v ∈ s → (∀ g, L (π.ρ (mirabLift g) v) = 0) → v = 0
  fill (f : Test ψ n) : ∃ v ∈ s, ∀ g, L (π.ρ (mirabLift g) v) = eval g f

/-- If we have all tests then we can also cover the full mirabolic
restriction of one test a rank higher. -/
lemma Full.cover {s : π.Sub} (hs : Full π ψ L s) (h : IsWh π ψ L)
    (f : Test ψ (n+1)) :
    ∃ v ∈ s, ∀ p : mirab (n+1) K, L (π.ρ p v) = eval p.val f := by
  let F (g : MGL n K) := eval (embedUL (Nat.le_succ n) g) f
  have hw : ψ.IsWhittaker F := by
    intro u g
    change eval (embedUL _ (u.val * g)) f = _
    rw [map_mul, eval_mul f ((embedUL_mem_unip ..).mpr u.property), simpleSum_embedUL]
    rfl
  have hl : IsLocallyConstant F := (eval_lc f).comp_continuous (continuous_embedUL _)
  have hc : HasSupport F := by
    obtain ⟨C,hC,hf⟩ := eval_compact f
    refine ⟨_, (isClosed_mirab.isClosedEmbedding_subtypeVal.isCompact_preimage hC).image
      continuous_mirabProj, fun g hg => ?_⟩
    obtain ⟨u,x,hx,e⟩ := hf (mirabLift g).val hg
    let p := up u
    let y := p⁻¹ * mirabLift g
    have hy : y.val ∈ C := by
      change u.val⁻¹ * (mirabLift g).val ∈ C
      rwa [e, inv_mul_cancel_left]
    refine ⟨⟨_,(mirab_mem_unip_iff p).mp u.property⟩,_,⟨y,hy,rfl⟩,?_⟩
    change g = mirabProj p * mirabProj y
    rw [← map_mul, show p*y = mirabLift g from mul_inv_cancel_left .., mirabProj_mirabLift]
  obtain ⟨v,hv,e⟩ := hs.fill (testOf F hw hl hc)
  refine ⟨v,hv,fun p => ?_⟩
  obtain ⟨x,g,rfl⟩ := decomp p
  have hm : (col x).val ∈ unip (n+1) K := column_mem_unip _
  rw [π.ρ_mul, h _ hm, e, eval_testOf, Subgroup.coe_mul, eval_mul _ hm]
  rfl

omit [LocalFld K] [IsUltrametricDist K] in
lemma same_row {g k : MGL n K} (h : lastRow g = lastRow k) :
    ∃ p : mirab n K, g = p.val * k := by
  have hp : g*k⁻¹ ∈ mirab n K := by
    rw [mem_mirab, lastRow_mul, h, ← lastRow_mul, mul_inv_cancel, lastRow_one]
  exact ⟨⟨_,hp⟩,(inv_mul_cancel_right g k).symm⟩

omit [LocalFld K] [IsUltrametricDist K] in
lemma last_ne (g : MGL (n+1) K) : lastRow g ≠ 0 := by
  intro hz
  have h : eLast (n+1) K = 0 := by
    rw [← lastRow_one, ← mul_inv_cancel g, lastRow_mul, hz, Matrix.zero_vecMul]
  simpa [eLast_succ] using congrFun h (Fin.last n)

section
variable [Geometry K]
variable {π : SmRep (mirab (n+2) K)} {L : π →ₗ[ℂ] ℂ} {W : SmRep (mirab (n+1) K)}
  {q : π →ₗ[ℂ] W} {l : W →ₗ[ℂ] ℂ}

/-- The inductive step. -/
lemma Full.step (hψ : ψ ≠ 1) (h : Fiber π ψ W q) {s : W.Sub}
    (hl : IsWh W ψ l) (he : ∀ v, L v = l (q v)) (hs : Full W ψ l s) :
    Full π ψ L (h.liftSub s) where
  sep := by
    rintro v ⟨hb,hv⟩ hz
    apply h.ker hψ v hb
    intro g
    refine hs.sep _ (hv g) (fun a => ?_)
    rw [← h.map_mirab]
    exact (he _).symm.trans (hz _)
  fill f := by
    let P (g) (w) := w ∈ s ∧ l w = eval g f
    obtain ⟨C,hc,supp⟩ := eval_compact f
    have h0 : 0 ∉ lastRow '' C := by rintro ⟨g,-,hz⟩; exact last_ne g hz
    have hp : ∀ g, lastRow g ∉ lastRow '' C → P g 0 := by
      intro g hg
      refine ⟨s.zero_mem, ?_⟩
      rw [map_zero]
      symm
      by_contra hn
      obtain ⟨u,x,hx,rfl⟩ := supp g hn
      exact hg ⟨x,hx,(lastRow_mul_of_mem_unip u.property x).symm⟩
    have local_patch : ∀ r ∈ lastRow '' C, ∃ U ∈ 𝓝 r, ∃ v,
        ∀ g, lastRow g ∈ U → P g (fwd π q g v) := by
      rintro _ ⟨g,-,rfl⟩
      obtain ⟨w,hw,ew⟩ := hs.cover hl ((Test ψ _).ρ g f)
      obtain ⟨v₀,rfl⟩ := h.coinv.surjective w
      let v := π.ρ (mirabLift g⁻¹) v₀
      have t : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
        rw [← inv_mul_cancel g]
        exact (continuous_const.mul continuous_id).tendsto g
      have t' : Tendsto (fun k => mirabLift (g⁻¹*k)) (𝓝 g) (𝓝 1) :=
        (by simpa only [map_one] using! (continuous_mirabLift.tendsto 1).comp t)
      refine ⟨_, Geometry.open_last.image_mem_nhds
        ((t.eventually (eval_smooth f)).and (t'.eventually (π.smooth v))), v, ?_⟩
      rintro x ⟨k,⟨ef,ev⟩,ex⟩
      obtain ⟨p,rfl⟩ := same_row ex.symm
      have fk : fwd π q k v = q v₀ := by
        change q (π.ρ _ v) = _
        rw [← mul_inv_cancel_left g k, map_mul, π.ρ_mul, ev]
        dsimp only [v]
        rw [← π.ρ_mul, ← map_mul, mul_inv_cancel, map_one, π.ρ_one]
      rw [h.map_mirab, fk]
      refine ⟨s.stable p hw, ?_⟩
      rw [ew, eval_ρ]
      simpa [mul_assoc] using (ef (p.val*g)).symm
    obtain ⟨v,b,e⟩ := h.glue hψ P (hc.image continuous_lastRow) h0 hp local_patch
    exact ⟨v,⟨b,fun g => (e g).1⟩, fun g => (he _).trans (e g).2⟩

end

lemma base {π : SmRep (mirab 1 K)} {L : π →ₗ[ℂ] ℂ}
    (hL : L ≠ 0) : ∃ s, Full π ψ L s := by
  have one (p : mirab 1 K) : p = 1 := by
    obtain ⟨x,g,rfl⟩ := decomp p
    rw [Subsingleton.elim x 1, Subsingleton.elim g 1, map_one, map_one, mul_one]
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 :=
    by_contra fun h => hL (LinearMap.ext fun v => by_contra fun n => h ⟨v,n⟩)
  refine ⟨⟨Submodule.span ℂ {v}, fun p x hx => by rwa [one p,π.ρ_one]⟩, ?_, ?_⟩
  · intro x hx e
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    specialize e 1
    rw [map_one, π.ρ_one, map_smul, smul_eq_mul] at e
    rw [(mul_eq_zero.mp e).resolve_right hv, zero_smul]
  · intro f
    refine ⟨(eval 1 f / L v) • v, Submodule.mem_span_singleton.mpr ⟨_,rfl⟩, fun g => ?_⟩
    rw [Subsingleton.elim g 1, map_one, π.ρ_one, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

lemma full_exists [Geometry K] (hψ : ψ ≠ 1) (h : IsWh π ψ L) (hne : L ≠ 0) :
    ∃ s, Full π ψ L s := by
  induction n with
  | zero => exact base hne
  | succ n ih =>
    obtain ⟨W,q,hq,l,nl,hl,e⟩ := fiber_exists h hne
    obtain ⟨s,hs⟩ := ih hl nl
    exact ⟨_, hs.step hψ hq hl e⟩

lemma Full.ext {s : π.Sub} (hs : Full π ψ L s) {v w} (hv : v ∈ s) (hw : w ∈ s)
    (e : ∀ g, L (π.ρ (mirabLift g) v) = L (π.ρ (mirabLift g) w)) : v = w :=
  sub_eq_zero.mp (hs.sep _ (s.toSubmodule.sub_mem hv hw)
    (fun g => by rw [map_sub, map_sub, e, sub_self]))

lemma Full.lift {s : π.Sub} (hs : Full π ψ L s) :
    ∃ j : Test ψ n →ₗ[ℂ] π, (∀ f, j f ∈ s) ∧
      ∀ f g, L (π.ρ (mirabLift g) (j f)) = eval g f := by
  choose j hj e using hs.fill
  exact ⟨{
    toFun := j
    map_add' _ _ := hs.ext (hj _) (s.add_mem (hj _) (hj _))
      fun g => by rw [e, map_add, map_add, map_add, e, e]
    map_smul' _ _ := hs.ext (hj _) (s.smul_mem _ (hj _))
      fun g => by rw [e, map_smul, map_smul, map_smul, e]; rfl
  }, hj, e⟩

lemma col_test (x : Col n K) (f : Test ψ n) :
    ∃ f' : Test ψ n, ∀ g, eval g f' = wave ψ x (lastRow g) * eval g f := by
  refine ⟨testOf (fun g => wave ψ x (lastRow g) * eval g f) ?_ ?_ ?_, fun _ => rfl⟩
  · intro u g
    dsimp only
    rw [lastRow_mul_of_mem_unip u.property, eval_mul f u.property, mul_left_comm]
    rfl
  · exact ((wave_lc ψ x).comp_continuous continuous_lastRow).mul (eval_lc f)
  · obtain ⟨C,hc,h⟩ := eval_compact f
    exact ⟨C,hc,fun g he => h g (right_ne_zero_of_mul he)⟩

end Model
open Model

variable [LocalFld K] [IsUltrametricDist K] [Geometry K]

public theorem lift_test {π : SmRep (MGL (n+1) K)} (hψ : ψ ≠ 1)
    (L : wh ψ π) (hL : L ≠ 0) :
    ∃ j, Lifts L j := by
  let V := π.pull (mirab _ _).subtypeₜ
  have hl : IsWh V ψ L.val := fun p hp => L.property _ hp
  obtain ⟨s,hs⟩ := full_exists hψ hl fun e => hL (Subtype.ext e)
  obtain ⟨j,hj,e⟩ := hs.lift
  refine ⟨j,e,?_,?_⟩
  · intro g f
    change _ = V.ρ (mirabLift g) (j f)
    refine hs.ext (hj _) (s.stable _ (hj _)) fun k => ?_
    rw [e, ← V.ρ_mul, ← map_mul, e, eval_ρ]
  · intro x f
    obtain ⟨f',hf'⟩ := col_test (Multiplicative.ofAdd x) f
    refine ⟨f',hs.ext (hj _) (s.stable (col _) (hj _)) (fun g => ?_), hf'⟩
    rw [e,hf',← e]
    exact (Model.move g hl.sees (Multiplicative.ofAdd x) (j f)).symm

end OAI.RepresentationTheory.Langlands.Mirabolic
