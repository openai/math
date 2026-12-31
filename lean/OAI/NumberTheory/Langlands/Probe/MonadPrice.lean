module

public import OAI.NumberTheory.Langlands.Probe.WideMonad
public import OAI.NumberTheory.Langlands.Probe.MonadTest
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Probe.DisplayCriterion
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Monadic price descent by iterated orthogonality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u v w

open CategoryTheory Limits TriCat

variable {C D : TriCat.{0}} {C' : TriCat.{u}} {D' : TriCat.{v}}

/-- Family of lows. -/
def lowTest (Q : Price D) (j : D ⥤ D') (p : ℝ) : {Y : D // Q.Low p Y} → D' :=
  fun Y => j.obj Y

lemma lowTest_loops (Q : Price D) {j : D ⥤ D'} (hj : Exact j) (p : ℝ) :
    HasLoops (lowTest Q j p) := by
  rintro ⟨Y, hY⟩
  obtain ⟨X, s⟩ := D.exists_loop Y
  have hX := (Q.low_susp (p := p) s).mp (Q.low_mono hY (by linarith))
  exact ⟨⟨X, hX⟩, s.map hj⟩

namespace WideMonad

variable {F : C ⥤ D} {i : C ⥤ C'} {j : D ⥤ D'} {L : D' ⥤ C'} {R : C' ⥤ D'}

private lemma orth_low (m : WideMonad F i j L R)
    (Q : Price D) (p : ℝ) (X : C') (hX : Tested L R (lowTest Q j p) (R.obj X))
    (Y : C) (hY : Q.Low p (F.obj Y)) (f : X ⟶ i.obj Y) : f = 0 := by
  have h := Tested.high m.left m.right (lowTest_loops Q m.inc'.exact p)
  obtain ⟨adj⟩ := m.adj
  refine h.orth adj m.right m.sums m.det hX ?_ f
  intro W hW g
  obtain ⟨e⟩ := m.comm Y
  rw [← cancel_mono e.inv, zero_comp]
  exact hW.orth ⟨_, hY⟩ _

theorem display (m : WideMonad F i j L R) (Q : Price D)
    (van : ∀ p (X : D), Q.High p X → Tested L R (lowTest Q j p) (j.obj X)) :
    ∃ P : Price C, P.Display Q F := by
  apply displayCriterion Q m.exact
  · intro p X Y hX hY f
    obtain ⟨e⟩ := m.comm X
    exact m.inc.zero_of_map (m.orth_low Q p _ ((van _ _ hX).of_iso e) Y hY _)
  · intro p X
    obtain ⟨H, N, hi, lo, t⟩ := Q.exists_cut p (F.obj X)
    obtain ⟨e⟩ := m.comm X
    obtain ⟨adj⟩ := m.adj
    have t' := (t.map m.inc'.exact).of_iso (.refl _) e (.refl _)
    have h := Tested.high m.left m.right (lowTest_loops Q m.inc'.exact p)
    obtain ⟨U, V, s, ⟨eu⟩, ⟨ev⟩⟩ := h.lift adj m.right m.sums t' (van _ _ hi)
      (fun _ hw => hw.orth ⟨_, lo⟩)
    obtain ⟨A, ⟨a⟩⟩ := m.small U ⟨H, ⟨eu.symm⟩⟩
    obtain ⟨B, ⟨b⟩⟩ := m.small V ⟨N, ⟨ev.symm⟩⟩
    refine ⟨A, B, ?_, ?_, m.inc.of_ext (s.of_iso a.symm (.refl _) b.symm)⟩
    · obtain ⟨d⟩ := m.comm A
      obtain ⟨w⟩ := m.inc'.iso (d ≪≫ R.mapIso a ≪≫ eu)
      exact Q.high_iso hi w.symm
    · obtain ⟨d⟩ := m.comm B
      obtain ⟨w⟩ := m.inc'.iso (d ≪≫ R.mapIso b ≪≫ ev)
      exact Q.low_iso lo w.symm

variable {E : TriCat.{0}} {E' : TriCat.{w}}
variable {G : C ⥤ E} {k : E ⥤ E'} {S : C' ⥤ E'}

private lemma adj_orth {U : C' ⥤ E'} {V : E' ⥤ C'} (a : U ⊣ V)
    {X : C'} {Y : E'} :
    (∀ f : U.obj X ⟶ Y, f = 0) ↔ ∀ f : X ⟶ V.obj Y, f = 0 :=
  ⟨fun h _ => (a.homEquiv _ _).symm.injective ((h _).trans (h _).symm),
   fun h _ => (a.homEquiv _ _).injective ((h _).trans (h _).symm)⟩

theorem cross_low (m : WideMonad F i j L R)
    (Q : Price D) (Q' : Price E)
    (hk : Inclusion k) (comm : ∀ X : C, Nonempty (k.obj (G.obj X) ≅ S.obj (i.obj X)))
    {V : E' ⥤ C'} (a : V ⊣ S)
    (p q : ℝ)
    (van : ∀ Y : E, Q'.High q Y → Tested L R (lowTest Q j p) (R.obj (V.obj (k.obj Y))))
    (X : C) (hX : Q.Low p (F.obj X)) : Q'.Low q (G.obj X) := by
  obtain ⟨e⟩ := comm X
  apply Q'.low_of_orth
  intro Y hY f
  apply hk.zero_of_map
  rw [← cancel_mono e.hom, zero_comp]
  exact (adj_orth a).mp (m.orth_low Q p _ (van Y hY) X hX) _

theorem cross_high (m : WideMonad F i j L R)
    (Q : Price D) (Q' : Price E)
    (hk : Inclusion k) (comm : ∀ X : C, Nonempty (k.obj (G.obj X) ≅ S.obj (i.obj X)))
    {V : E' ⥤ C'} (a : S ⊣ V) (hv : Exact V)
    (p q : ℝ)
    (van : ∀ X Y, Q.High p X → Q'.Low q Y → ∀ n : ℕ,
      ∀ f : S.obj (L.obj (((L ⋙ R).obj)^[n] (j.obj X))) ⟶ k.obj Y, f = 0)
    (X : C) (hX : Q.High p (F.obj X)) : Q'.High q (G.obj X) := by
  obtain ⟨b⟩ := m.adj
  let K := k ⋙ V ⋙ R
  have hk' : Exact K := hk.exact.comp (hv.comp m.right)
  have vt : Tested L R (lowTest Q' K q) (j.obj (F.obj X)) := by
    rintro n ⟨Y, hY⟩
    exact (adj_orth b).mp ((adj_orth a).mp (van _ Y hX hY n))
  obtain ⟨e⟩ := m.comm X
  obtain ⟨d⟩ := comm X
  have h := Tested.high m.left m.right (lowTest_loops Q' hk' q)
  apply Q'.high_of_orth
  intro Y hY f
  apply hk.zero_of_map
  rw [← cancel_epi d.inv, comp_zero]
  exact (adj_orth a).mpr
    (h.orth b m.right m.sums m.det (vt.of_iso e) (fun _ hw => hw.orth ⟨Y, hY⟩)) _

end WideMonad

end OAI.NumberTheory.Langlands.Probe
