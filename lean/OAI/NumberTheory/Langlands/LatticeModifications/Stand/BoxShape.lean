module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Outline
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxUpper

/-!
# Bridge for box upper
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup MGL Filter

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I}

namespace Stand

open Crystal

variable {r : Station I l y} {A : Badges} {v : Viewport U} {B : Stand r.v Z}
  {X : Type*} [Lattice X] [Ranked X] [Lowers X] [OrderBot X]
  {P : Surface (U.Sky (r.poses A)) X}

lemma declines {K} (h : ∀ z ∈ K, P.Rich (B.sky r A v z)) :
    Declines K (B.ask r A v P) := by
  have f {z} (hz : z ∈ K) (b) :
      P.Forms (B.ask r A v P z b) (B.sky r A v z) (fun _ => b) :=
    (h z hz).forms (.const (sky_open ..) _)
  exact ⟨fun _ => ask_nonpos _ le_rfl,
    fun hz b _ hs => ((f hz b).lower hs).eq (f hz _),
    fun hz hz' e b => (f hz' _).extend (f hz _) (B.sky_anti _ _ _ e)⟩

lemma Upper.outline (u : B.Upper r A v P) :
    Outline (wing B.cone) (B.ask r A v P) :=
  ⟨declines (fun _ => u.rich), u.gate⟩

lemma Upper.cap (u : B.Upper r A v P) :
    SoftCap (wing B.cone) (B.ask r A v P) (r.s0.sigma A * B.area) := by
  intro z hz h t ht
  rw [u.outline.toDeclines.clip_eq hz _ ht.le]
  exact u.cost hz h t ht.le

lemma Upper.tail (u : B.Upper r A v P) {z} (hz : z ∈ wing B.cone) (h : ℝ) :
    TailLE (B.ask r A v P z h) ⊥ (r.s0.sigma A * B.area * simplexVol z h) :=
  u.cap z hz h

lemma Upper.of_core
    (rich : ∀ z ∈ B.cone, P.Rich (B.sky r A v z))
    (gate : ∀ x, Gate B.cone fun z h => B.ask r A v P z h ≤ x)
    (cap : SoftCap B.cone (B.ask r A v P) (r.s0.sigma A * B.area)) :
    B.Upper r A v P := by
  have he {z} (hz : z ∈ wing B.cone) : P.Rich (B.sky r A v z) := by
    obtain ⟨x, hx, -, e⟩ := B.goodCone.between hz one_pos zero_lt_one
    exact (rich x hx).subset (B.sky_anti _ _ _ (by simpa using e))
  have d := declines (fun _ => he)
  have q : Outline B.cone (B.ask r A v P) := ⟨declines rich, gate⟩
  refine ⟨he, (q.winged B.goodCone d).gate, ?_⟩
  intro z hz h t ht
  rw [← d.clip_eq hz h ht]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact cap.winged B.goodCone d
      (mul_nonneg (r.s0.sigma_pos A).le B.area_nonneg) z hz h t ht

end Stand

end OAI.NumberTheory.Langlands.LatticeModifications
