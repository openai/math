module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Ferry
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.TailInvariant
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Rim
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SceneContinuous

/-!
J-motion preserves uniform anchorability on compacts.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology

namespace Wall.FieldOver

variable {G : Ground} (F : FieldOver G)


lemma moor (d : ℝ) (n : ℕ) {K : Set G.J} (hK : IsCompact K) :
    ∀ᶠ m in atTop, ∀ j ∈ K, ∀ x : Coset G.n G.E F.W F.Frame,
      x.Anchored d n → (F.gauge j • x).Anchored d m := by
  have one (x : Coset G.n G.E F.W F.Frame) :
      ∀ᶠ m in atTop, ∀ j ∈ K, (F.gauge j • x).Anchored d m := by
    let U (k : G.J) := {j | Coset.Close (Tags.depth G.p F.K d) (F.gauge j • x) (F.gauge k • x)}
    have un k : U k ∈ 𝓝 k := by
      have t : Tendsto (fun j : G.J => j * k⁻¹) (𝓝 k) (𝓝 1) :=
        mul_inv_cancel k ▸ tendsto_id.mul tendsto_const_nhds
      filter_upwards [t.eventually (F.eventually_close_one d (F.gauge k • x))] with j hj
      rw [← mul_smul, ← map_mul, inv_mul_cancel_right] at hj
      exact hj.symm
    obtain ⟨s,-,cov⟩ := hK.elim_nhds_subcover U fun k _ => un k
    have : ∀ᶠ m in atTop, ∀ k : s, (F.gauge k • x).Anchored d m := by
      refine eventually_all.mpr fun k => ?_
      obtain ⟨m,h⟩ := (F.gauge k • x).exists_anchored d
      exact (eventually_ge_atTop m).mono fun _ => h.mono le_rfl
    filter_upwards [this] with m h j hj
    obtain ⟨k,kj⟩ := Set.mem_iUnion.mp (cov hj)
    obtain ⟨ks,kj⟩ := Set.mem_iUnion.mp kj
    obtain ⟨i,hi,ik⟩ := h ⟨k,ks⟩
    exact ⟨i,hi,Coset.Close.trans kj ik⟩
  let y (i : Fin (n+1)) : Coset G.n G.E F.W F.Frame := Coset.anchor i
  filter_upwards [eventually_all.mpr fun i => one (y i)] with m h j hj x hx
  obtain ⟨i,hi,ix⟩ := hx
  obtain ⟨k,hk,ky⟩ := h ⟨i,Nat.lt_succ_iff.mpr hi⟩ j hj
  exact ⟨k, hk, (ix.smul (.refl _ _)).trans ky⟩

end Wall.FieldOver

namespace Bay

open Worth Supply Custodian PIT

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {s : Spire l}

lemma glide_beats {a : Airspace s} {f g : s.Pair → ℝ} (h : (shore a).Beats f g) :
    Glide Slide s f g := by
  intro n
  obtain ⟨m,K,hK,go⟩ := h n
  obtain ⟨k,⟨nk,mk⟩,move⟩ :=
    (((eventually_ge_atTop n).and (eventually_ge_atTop m)).and
      (l.field.moor ((n:ℝ)+1)⁻¹ n (hK.image continuous_inv))).exists
  refine ⟨k, fun x y hx hy _ => ?_⟩
  obtain ⟨j,hj,v,tier,le⟩ := go x y hx.1 hy.1
  refine ⟨x,y.window (1,j,v),Slide.refl x,⟨_,_,rfl⟩,hx.mono nk,⟨tier.mono mk,?_⟩,le⟩
  intro b
  change (s.q.shift j⁻¹ (y.string b)).Anchored _ _
  have d := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1)
    (add_le_add_left (Nat.cast_le.mpr nk) _)
  rw [one_div, one_div] at d
  exact ⟨fun i => (move j⁻¹ ⟨_,hj,rfl⟩ _ ((hy.2 b).1 i)).mono d le_rfl,
    fun i => ((hy.2 b).2 i).mono d nk⟩

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}

lemma slide_ferries [HaveTrajectory] [ShellAPI] :
    Ferries (l := l) Slide H := by
  intro d A sub _
  filter_upwards [(legitimate sub).keeps_strict] with i strict P Q off goes
  exact d.r.cut_inFilm (d.member i).choir ⊤ A i strict
    ⟨fun k => ⟨fun b => by
      obtain ⟨j,v,e⟩ := goes k
      exact ⟨(1,j,v),rfl,by rw [e]; rfl⟩⟩, off⟩

end Bay
end OAI.NumberTheory.Langlands.LatticeModifications
