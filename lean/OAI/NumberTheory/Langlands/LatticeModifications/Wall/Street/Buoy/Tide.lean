module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Shingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Tests
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sonar

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Clip
namespace Buoy
variable {T : Trait S} {j : S.Panel} {X : Space R.k} {G : GD X}
    {s : Parameter G} {u : EStamp G}
    {F : FieldOver R.toGround} {t : Tag R.p F.K}
    {y : X F.ring} (α : pegTag T j (s.val y) = t.α)
    {D : ℝ} {r : F.ring} (b : Buoy D r)
include b α

lemma probe (h : u.ideal.val y ≤ Ideal.span {r}) :
    Probe T j s u y r (castaway F t D) where
  perfect := inferInstance
  divides := h
  kill := by
    rw [castaway, RingHom.comp_apply, show (F.ashore D) (WittVector.teichmuller R.p r) = 0
      from b.dock.fund.cost, map_zero]
  tag := by
    rw [α, castaway, RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  coeff _ := rfl

lemma factor {C : Tank R} {ψ : F.W →+* C} (p : Probe T j s u y r ψ) :
    ∃ g : shingle F t D ⟶ C, ∀ w, g (castaway F t D w) = ψ w := by
  have surj : Function.Surjective (castaway F t D) :=
    (F.leg t D).surjective.comp b.dock.fund.surj
  have hk : RingHom.ker (castaway F t D) ≤ RingHom.ker ψ := by
    intro x hx
    change F.sieve t D (F.ashore D x) = 0 at hx
    rw [b.log, F.sieve_zero _ b.nz, Ideal.mem_span_pair, ←α] at hx
    obtain ⟨a,c,rfl⟩ := hx
    rw [RingHom.mem_ker, map_add, map_mul, map_mul, p.kill, p.tag]
    simp
  let g := (castaway F t D).liftOfSurjective surj ⟨ψ,hk⟩
  have e (w) : g (castaway F t D w) = ψ w := RingHom.liftOfSurjective_comp_apply ..
  exact ⟨CommAlgCat.ofHom { g with commutes' := fun w => (e _).trans (p.coeff w) },e⟩

lemma passes_iff {Z : Space (WittVector R.p R.k)} (w : Through T j s u Z) (I : QIdeal Z)
    (h : u.ideal.val y ≤ Ideal.span {r}) :
    w.Passes I y r ↔ I.val (w.point (b.probe α h)) = ⊥ := by
  refine ⟨fun p => p.2 _, fun hp => ⟨h, ?_⟩⟩
  intro C ψ p
  obtain ⟨g,e⟩ := b.factor α p
  rw [←w.naturality (𝟙 _) g (b.probe α h) p (X.map_id y) dvd_rfl, I.naturality, hp, Ideal.map_bot]
  intro x
  rw [e]
  change _ = ψ (WittVector.map (RingHom.id _) x)
  rw [WittVector.map_id, RingHom.id_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy
