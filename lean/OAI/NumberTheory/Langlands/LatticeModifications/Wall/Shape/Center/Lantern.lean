module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Harrier
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteCargo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Breakers
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sonar
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! # Building a mosaic latch -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open _root_.CategoryTheory AG Space perfection
variable {R : Roster} {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+} {l : ℕ}

lemma safe_body {A : R.Alg} (hl : 0 < (l : ℕ∞))
    (x : S.atlas ⊤ A) :
    c.safe x ↔ (c.seed hl).ideal.zeros.mem
      ((S.page l).app ((S.forget le_top).app x)) := by
  have e : front hl ((S.page l).app ((S.forget le_top).app x)) =
      Matrices.map WittVector.constantCoeff (S.full x) := by
    have he :
        (JetRing.residue hl).comp ((JetRing.map (core.proj R.p A).hom.toRingHom).comp
          (JetRing.lower le_top)) =
          WittVector.constantCoeff.comp (R.unjet A) := by
      apply RingHom.ext
      intro z
      obtain ⟨v,rfl⟩ := JetRing.of_surjective z
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, Ground.unjet_of,
        JetRing.lower_of,JetRing.map_of, JetRing.residue_of]
      rfl
    exact congrArg (fun f => Matrices.map f x) he
  rw [c.mem_seed,e,safe]


variable {hl : 0 < (l : ℕ∞)}
    (K : (c.harrier T n hl).Cargo T n)

lemma cargo_calm (x : S.atlas ⊤ R.home)
    (h : (S.forget le_top).app x ∈ Set.range K.Q.map.app) : Calm x := by
  apply c.safe_calm
  rw [safe_body hl]
  obtain ⟨y,hy⟩ := h
  let z := ((c.seed hl).q.perfection R.p).app y
  have e : inv (S.script l) ≫ S.page l = proj R.p _ :=
    (S.script_proj l ▸ IsIso.inv_hom_id_assoc _ _)
  rw [← hy]
  change (c.seed hl).ideal.zeros.mem ((inv (S.script l) ≫ S.page l).app (((c.seed hl).c.perfection R.p).app z))
  rw [e, ← comp_app, Hom.perfection_proj]
  exact ((proj R.p _).app z).2

variable [IntegralLang R.p R.n R.E]

def lantern (sz : R.p^(n : ℕ) + 1 ≤ l) : c.Latch T n where
  level := l
  pos := by simpa [Nat.succ_le_iff] using hl
  M := K.M
  pol := K.polarized
  cloak := K.cloak
  basic h := (cargo_calm K _ h).lift
  badge b h := (cargo_calm K _ h).white b
  read C t h a ha _ hat x y hp hy w hw := by
    change K.e.ideal.val y = _ at hw
    rw [K.ideal] at hw
    apply c.depth_seiche T n a C x t h hat ha w
    exact (c.pen_seiche T n a C x sz (K.M.map.app y) hp hy).symm.trans hw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
