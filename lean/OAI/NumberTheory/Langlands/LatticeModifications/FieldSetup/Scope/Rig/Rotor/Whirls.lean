module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor.Veer
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Still

/-!
# Whirl from uniform rotor geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor

open MGL Gale Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {k : Z} {a : l.Rig} {z : S.Timbre p} {c : ℕ}

open Tori Filter _root_.Topology

private lemma calib (K κ cut : ℝ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ price > 0, ∀ T : ℝ, ∃ L, ∀ H ≥ L, ∃ d ≥ cut, κ*H ≤ d ∧
      T ≤ R*d ∧ price * (R*d) + 2*K ≤ 2*ε*H := by
  let m := max 1 κ
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨ε / ((R*m)), by positivity, fun T => ?_⟩
  refine ⟨max (max 0 (cut/m)) (max (T/(R*m)) (2*K/ε)), ?_⟩
  simp only [ge_iff_le, max_le_iff]
  rintro H ⟨⟨h₀,h₁⟩,h₂,h₃⟩
  refine ⟨m*H, (div_le_iff₀' hm).mp h₁,
    mul_le_mul_of_nonneg_right (le_max_right ..) h₀, ?_, ?_⟩
  · rw [← mul_assoc]
    exact (div_le_iff₀' (mul_pos hR hm)).mp h₂
  · rw [← mul_assoc R, ← mul_assoc, div_mul_cancel₀ _ (mul_pos hR hm).ne']
    linarith only [(div_le_iff₀' he).mp h₃]

private lemma stable {list : Set (Stave S.aux ℤ)} (hl : list.Finite)
    (a : l.Rig) (z₁) {T} (hT : 0 < T) :
    ∀ᶠ j in 𝓝 (1 : l.J), ∀ B ∈ list, ∀ z, TagSynch T z z₁ →
      Synch T (a.cm B z) ((a.cue z).shift j (a.cm B z)) := by
  refine (eventually_all_finite hl).mpr fun B _ => ?_
  filter_upwards [(a.cue z₁).still (a.cm B z₁) hT T] with j hj z hz
  exact hj z hz _ (a.cm_synch hz.symm _)

lemma whirl [EscapeAPI l] (hs : S.Strong p) (extract : Mast.Rotor.Extraction l)
    (t : l.Nest) (h : t.Ready) (z₀) (w : Arrays S Z) (solo : ∀ i, i = k)
    (a : l.Rig) {z₁ β} (lit : (a.cue z₁).Lit a.active β)
    (r : ℝ) (B c : ℕ) (cut : ℝ) {R : ℝ} (hR : 0 < R)
    (near : ∀ T > (0 : ℝ), ∃ δ, ∀ v : Venue l (fun _ => t.shape),
      TagSynch δ z₀ (v.tag k) →
      ∃ z, ∃ o : a.mast.Rotor z (v.quake k) c, TagSynch T z z₁ ∧ o.Pumps B r ∧
        (∀ s aux d, o.ride s (a.cm aux z) = ((t.pose h (v.tag k) aux d).string s)) ∧
        ∀ d ≥ cut, ∀ s x y, Synch (R*d) x y → Synch d (o.ride s x) (o.ride s y))
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    t.Whirls h z₀ w k n ε := by
  obtain ⟨E,hE,full⟩ := EscapeAPI.escape hs a
  obtain ⟨P,hP,extract⟩ := extract w B r
  obtain ⟨C,K,hC,ex⟩ := extract P le_rfl
  refine ⟨P,hP, max B (E (n+c)+c), E (n+c)+c, fun κ => ?_⟩
  obtain ⟨price,hp,wide⟩ := calib K κ cut hR he
  obtain ⟨T,hT,list,hl,stencil⟩ := full.torus hC hp lit
  obtain ⟨L,wide⟩ := wide T
  obtain ⟨δ,near⟩ := near T hT
  refine ⟨L,δ,_, (stable hl a z₁ hT), list,hl,
    fun v tag rain allowed H hH f b cl => ?_⟩
  obtain ⟨d,hd,le,hD,pay⟩ := wide H hH
  obtain ⟨z,o,hz,pump,center,sync⟩ := near v tag
  obtain ⟨u,test,recov⟩ := ex v solo o pump (E (n+c)) (le_max_right ..) (by omega) f b cl
  obtain ⟨e,label,A,hA,veer⟩ :=
    veer hE stencil hz cl ⟨1,zero_lt_one,test.rig⟩ recov (le_max_right ..) hT hD pay
  refine ⟨e,S.levels.subset (Nat.le_add_right ..) label,A,hA,fun j hj => ?_⟩
  obtain ⟨x,hx,tier,low⟩ := veer _ (hj A hA z hz)
  refine ⟨_,tier,rfl,rfl,low,fun s => ?_⟩
  rw [← center, ← o.shift]
  exact (sync d hd s _ _ hx).mono le

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor
