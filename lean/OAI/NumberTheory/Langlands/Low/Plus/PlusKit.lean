module

public import OAI.NumberTheory.Langlands.Low.Plus.PlusTransport
import OAI.NumberTheory.Langlands.Store.TandemRoutes

/-! Put a countably directed battery store on enlarged wires. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Plus

open scoped Ac
open Filter Topology

variable {I : Type} {U : UFrame I}
variable {K C : Ac.{0}} [Tensor K] [Tensor C] {s : SpoolData K}
variable (G : TFun (U.spool fun _ => s) C)

/-- Mass inherited from spooled wires. -/
def mass (X : Plus G) := (U.spoolMass fun _ => s).mass X

theorem tends (X : Plus G) :
    Tendsto (fun i => s.mass (atIx G X i)) U.f (𝓝 (mass G X)) :=
  U.tendsto_spoolMass _ X

theorem mass_enter (X : K) : mass G (enter G X) = s.mass X :=
  tendsto_nhds_unique (tends ..) tendsto_const_nhds

variable {S : Store.{0}} {D : ChartBook S} {P : PackOn D K}
variable {G} (l : Local G) (p : P.Small s.mass)

private theorem small : (pack l p).Small (mass G) := by
  intro a
  exact tendsto_nhds_unique (tends ..)
    (tendsto_const_nhds.congr (fun i => (p (a i)).symm))

private theorem cofinal (r : P.Rich s.mass)
    (sz : ∀ v : ℝ, 0 ≤ v → ∃ X, s.mass X = v) : (pack l p).Cofinal (mass G) := by
  intro X hX
  let x (i) := atIx G X i
  let pos (i) := 1/2 < s.mass (x i)
  have hp : ∀ᶠ i in U.f, pos i :=
    (tends G X).eventually (lt_mem_nhds (by rw [hX]; norm_num))
  have aux (i) : ∃ (Y : K) (a : D.Chart),
      pos i → s.mass Y ≤ 2 ∧ Nonempty (IsoA (P.bat a) (Y ⊗ₒ x i)) := by
    by_cases h : pos i
    · unfold pos at h
      have hi : 0 < s.mass (x i) := by linarith
      obtain ⟨Y,hY⟩ := sz _ (inv_pos.mpr hi).le
      obtain ⟨a,⟨e⟩⟩ := r (Y ⊗ₒ x i) (by rw [s.mul, hY, inv_mul_cancel₀ hi.ne'])
      refine ⟨Y, a, fun _ => ⟨?_, ⟨e.symm⟩⟩⟩
      rw [hY, ← one_div, div_le_iff₀ hi]
      linarith
    · exact ⟨tUnit K, D.empty, fun hi => (h hi).elim⟩
  choose Y a h using aux
  let y : Plus G := ⟨Y, 2, hp.mono fun i hi => (h i hi).1⟩
  exact ⟨a, y, ⟨vecIso G l (battery G p a) (y ⊗ₒ X) pos (fun i hi => (h i hi).2.some) hp⟩⟩

variable {N : Ac.{0}} [Tensor N]

theorem supply [U.CI] [S.Pulls]
    (l : Local G)
    (sz : ∀ v : ℝ, 0 ≤ v → ∃ X, s.mass X = v)
    (hi : ∀ {X Y : Plus G}, IsoA X Y → mass G X = mass G Y)
    (J : TFun N K) (Q : PackOn D N) (hq : Q.Small (fun X => s.mass (J X))) :
    ∃ (T : Store.{0}) (B : ChartBook T) (R : PackOn B (Plus G))
      (ρ : S.Hom T) (g : D.Morphism B ρ),
      (∃ t : Q.Transport R g (J.seq (enter G)),
        Slotwise G Q J (full G) (adapter G) (enter G) t) ∧
      R.Small (mass G) ∧ R.Cofinal (mass G) ∧
      T.Pulls ∧ DirectedStore T ∧
      ∀ r : S.Routes, ∃ t, ρ.Serves r t := by
  have hi' : ∀ {X Y : K}, IsoA X Y → s.mass X = s.mass Y := by
    intro X Y e
    rw [← mass_enter G, ← mass_enter G]
    exact hi ((enter G).iso e)
  obtain ⟨κ,L,p,r,h⟩ := Padding.pad Q J s hi' hq
  let := Store.instPullsTandem (S := S) (T := Slots.store κ)
  refine ⟨_, _, pack l p, _, _, ⟨_, .padded l L p r⟩, small l p,
    cofinal l p r sz, inferInstance, inferInstance, fun q => ?_⟩
  obtain ⟨_,h⟩ := h q
  exact ⟨_, serves U h⟩

end OAI.NumberTheory.Langlands.Low.Plus
