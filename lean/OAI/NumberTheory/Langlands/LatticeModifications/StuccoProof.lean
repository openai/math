module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stucco
import OAI.NumberTheory.Langlands.OrthoRim
import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceNet
import OAI.NumberTheory.Langlands.LatticeModifications.Judges
import OAI.NumberTheory.Langlands.CubeChart.OK.PaintLoss
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Constructing multiresolution nets

Using `Plaque.Tiling`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open MGL Filter _root_.Topology Set CubeChart CubeChart.Splice
open scoped Classical Finset Pointwise

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} {r : Station I l y} {U : UFrame I} {A : Badges} {k : ℕ} {f : Badge}
  {X : Plinth r.v k}
  (ok : S.OkLie) (hf : Flight U A r.x r.micro) (fast : r.Fast U A k f)
  {K : Set (Offset S.n F)}

private abbrev side (r : Station I l y) (A : Badges) (k : ℕ) (i : I) (b : A.atSlot k) :=
  r.sideLen i b

private abbrev pane (r : Station I l y) (b : Badge) := S.chartAt (r.x b).style

private abbrev MeshSeq (r : Station I l y) (A : Badges) (k : ℕ) (f : Badge) :=
  ∀ i, Net (Offset S.n F) S.g (r.sideLen i f) (side r A k i)

include hf

private theorem big {b} (hb : b ∈ A.atSlot k) : BigMicro U (fun i => r.micro i b) :=
  hf.big b (Badges.mem_atSlot.mp hb).1

private theorem side_lim {b} (hb : b ∈ A.atSlot k) :
    Tendsto (fun i => r.sideLen i b) U.f (𝓝[>] 0) :=
  (big hf hb).side_small _

include fast

private theorem ratio {b} (hb : b ∈ A.atSlot k) (ne : b ≠ f) :
    Tendsto (fun i => r.sideLen i f / r.sideLen i b) U.f (𝓝 0) :=
  (hf.royal.ratio fast hb ne).side

private theorem price (b) (hb : b ∈ A.atSlot k) :
    Tendsto (fun i => (r.mixes i f b : ℝ) * r.sideMass i f / r.sideMass i b) U.f (𝓝 1) := by
  by_cases e : b = f
  · subst b
    simp_rw [mixes_self,Nat.cast_one,one_mul,div_self (sideMass_pos ..).ne']
    exact tendsto_const_nhds
  exact S.chart.branches_cost (fun _ => Chip.side_pos ..)
    (fun _ => Chip.side_pos ..) (ratio hf fast hb e)

include ok

private theorem mesh [Plaque.Tiling] (X : Plinth r.v k) (hk : K ∈ 𝓝 1) :
    ∃ N : MeshSeq r A k f,
      (∀ᶠ i in U.f, Wrapped X.mask K (fun b : A.atSlot k => pane r b) (N i)) ∧
      Tendsto (fun i => (N i).n * r.sideMass i f) U.f (𝓝 X.area) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ b : A.atSlot k, ∀ w,
        |(N i).count b w * r.sideMass i b - X.area| ≤ ε := by
  have h : Plan (Offset.Haar S.n F S.b) (fun b : A.atSlot k => pane r b)
      ⟨f,fast.1⟩ U.f (side r A k) :=
    ⟨fun b => ok.chartAt_ok _,fun _ => rfl,fun b => ok.chartAt_embed _ _,
      fun b => side_lim hf b.2,
      fun b ne => ratio hf fast b.2 (fun e => ne (Subtype.ext e)),
      fun b => price hf fast b b.2⟩
  exact h.net X.mask hk

omit fast in
private theorem swing {b : Badge} (fb : r.Fast U A k b) :
    ∀ᶠ i in U.f, ∀ a ∈ A.atSlot k,
      ∀ u ∈ (pane r b).cube (r.sideLen i b),
      ∀ g : Badge → Offset S.n F, (∀ c ∈ A.atSlot k, g c ∈ (pane r c).cube (r.sideLen i c)) →
      let z := u * ((g b)⁻¹ * g a)
      z ∈ (pane r a).cube ((r.x a).rim (r.micro i a)) ∧
        (a = b → z ∈ (pane r a).cube (r.sideLen i a)) := by
  rw [eventually_all_finset]
  intro a ha
  by_cases e : a = b
  · subst a
    refine Eventually.of_forall fun i u hu g hg => ?_
    rw [inv_mul_cancel,mul_one]
    exact ⟨(pane r b).cube_mono (Chip.side_le_rim ..) hu, fun _ => hu⟩
  · filter_upwards [(hf.royal.ratio fb ha e).swivel (big hf fb.1) (big hf ha)
      (ok.chartAt_ok (r.x a).style).toLocal (ok.chartAt_embed (r.x b).style _)]
      with i hi u hu g hg
    exact ⟨hi _ hu _ (hg _ fb.1) _ (hg _ ha), fun e' => (e e').elim⟩

omit ok hf fast in
private theorem labels {cost} (h : X.Good U cost) (N : MeshSeq r A k f) (hK : IsCompact K)
    (fit : ∀ᶠ i in U.f, Wrapped X.mask K (fun b : A.atSlot k => pane r b) (N i)) :
    ∃ x : ∀ i, Fin (N i).n → AutoSpace S.n F,
      (∃ m, ∀ᶠ i in U.f, ∀ j, x i j ∈ S.levels m) ∧
      ∀ᶠ i in U.f, ∃ w ∈ X.root i, ∀ j, x i j = w.addr ((N i).center j) := by
  let x (i) (j) := ((X.root i).map (fun w => w.addr ((N i).center j))).getD Classical.ofNonempty
  obtain ⟨n,hn⟩ := h.root
  obtain ⟨m,_,hm⟩ := S.levels_transport (X.mask.isJordan.compact.mul hK) n
  refine ⟨x, ⟨m, ?_⟩, ?_⟩
  · filter_upwards [hn,fit]
    rintro i ⟨w,(hw : X.root i = _),t⟩ hi j
    have hx : x i j = w.addr ((N i).center j) := by simp [x,hw]
    rw [hx]
    exact hm _ (mul_subset_mul subset_closure Subset.rfl (hi.mem j)) _ t.label
  · filter_upwards [hn]
    rintro i ⟨w,(hw : X.root i = _),_⟩
    exact ⟨w,hw,fun _ => by simp [x,hw]⟩

private theorem apply_stucco [Plaque.Tiling] {cost} (h : X.Good U cost) :
    Nonempty (r.Stucco U A k f X) := by
  obtain ⟨L,hL,hL'⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  obtain ⟨N,fit,total,count⟩ := mesh ok hf fast X hL'
  obtain ⟨x,tier,label⟩ := labels h N hL fit
  let br i b : Fin (N i).n → Fin (r.mixes i f b) :=
    if hb : b ∈ A.atSlot k then (N i).branch ⟨b,hb⟩ else fun _ => ⟨0,r.mixes_pos ..⟩
  refine ⟨⟨_,x,br,tier,price hf fast,total,?_,?_⟩⟩
  · intro b hb ε hε
    filter_upwards [fit,label,count (ε/2) (half_pos hε),
      (side_lim hf hb).eventually ((ok.chartAt_ok (r.x b).style).paintLoss X.mask (half_pos hε))]
    rintro i fits ⟨w,hw,hx⟩ c p v
    unfold br
    erw [dite_eq_left hb]
    change Fin (branches S.g (r.sideLen i f) (side r A k i ⟨b,hb⟩)) at v
    specialize c ⟨b,hb⟩ v
    refine ⟨c.trans (half_le_self hε.le), ?_⟩
    apply le_trans (p _ (N i).center {j | (N i).branch ⟨b,hb⟩ j = v} _
      (by
        intro g hg
        obtain ⟨j,hj,hg⟩ := fits.cover ⟨b,hb⟩ v g
          ⟨g,hg,1,(ok.chartAt_ok _).toLocal.one_mem (Chip.side_pos ..).le,mul_one g⟩
        exact ⟨j,by simpa,hg⟩)
      (fun j hj => by simp at hj ⊢; exact hj.1)
      (fun j hj hg => by simp at hj; exact hj.2 ⟨_,hw,_,hg,(hx j).symm⟩))
    exact (add_le_add_left (abs_le.mp c).2 _).trans (by rw [add_halves])
  · intro B sub hf' b fb
    have hb : b ∈ A.atSlot k := by
      obtain ⟨m,e⟩ := Badges.mem_atSlot.mp fb.1
      exact Badges.mem_atSlot.mpr ⟨sub m,e⟩
    filter_upwards [fit,label,swing ok hf' fb]
    rintro i fits ⟨w,hw,hx⟩ si _ ⟨w',hw',u,hu,rfl⟩ g hg v
    obtain rfl := Option.mem_unique hw hw'
    obtain ⟨j,hj,ha⟩ := fits.cover ⟨b,hb⟩ v (u * g b)
      (mul_mem_mul hu (hg _ fb.1))
    refine ⟨j,by unfold br; erw [dite_eq_left hb]; exact hj,?_⟩
    intro a ma
    obtain ⟨s,d⟩ := si a ma _ ha g hg
    refine ⟨_,s,d,?_⟩
    rw [hx]
    unfold FieldSetup.Scope.Quake.Loupe.addr
    rw [← mul_smul, ← mul_smul, ← mul_inv_rev, ← mul_inv_rev, ← map_mul, ← map_mul]
    simp [mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Station

open OAI.NumberTheory.Langlands in
public theorem OAI.NumberTheory.Langlands.LatticeModifications.hasStucco {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} [Plaque.Tiling] (ok : S.OkLie) :
    HasStucco S := ⟨fun hf fast h => Station.apply_stucco ok hf fast h⟩
