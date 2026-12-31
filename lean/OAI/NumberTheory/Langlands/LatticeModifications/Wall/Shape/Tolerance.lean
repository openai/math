module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tether
public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessStandard

/-! Precision through finite level l. The packed wallet after D turns
has relative precision l at cost D times the thickness. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG _root_.OAI.NumberTheory.Langlands.Witt Cable Gauge

variable {R : Roster} (S : Shape R) (i : R.I)
  {A : R.Alg} [PerfectRing A R.p] {l : ℕ}

lemma fil_jetRat_sub {x y : R.Jet ⊤ A}
    (h : JetRing.lower (le_top : (l:ℕ∞) ≤ ⊤) x = JetRing.lower le_top y) :
    (R.jetRat A x - R.jetRat A y).Fil l := by
  obtain ⟨u, rfl⟩ := JetRing.of_surjective x
  obtain ⟨v, rfl⟩ := JetRing.of_surjective y
  rw [JetRing.lower_of, JetRing.lower_of, JetRing.of_eq_iff] at h
  rw [Ground.jetRat, RingHom.comp_apply, RingHom.comp_apply, Ground.unjet_of,
    Ground.unjet_of, Laurent.fil_of_sub_iff]
  intro n hn
  rw [WittVector.map_coeff, WittVector.map_coeff, h n (by exact_mod_cast hn)]

lemma tether_jetRat {n : ℕ} {E : Type} {x y : Gauge n E (R.Jet ⊤ A)}
    (h : Gauge.map (JetRing.lower (le_top : (l:ℕ∞) ≤ ⊤)) x =
      Gauge.map (JetRing.lower le_top) y) :
    Tether l 0 (Gauge.map (R.jetRat A) x) (Gauge.map (R.jetRat A) y) := by
  refine ⟨bounded_jetRat x, bounded_jetRat y, ?_, ?_⟩
  · rw [sub_zero]; intro e i j
    exact fil_jetRat_sub (congrArg (fun g => matrix g e i j) h)
  · rw [sub_zero]; intro e i j
    exact fil_jetRat_sub (congrArg (fun g => matrix g⁻¹ e i j) h)

variable {x y : S.atlas ⊤ A}

section
variable (h : (S.forget (le_top : (l:ℕ∞) ≤ ⊤)).app x = (S.forget le_top).app y)
include h

lemma tether_move (j : (S.profile i).Panel) :
    Tether l 1 ((S.movePass i j).T x) ((S.movePass i j).T y) := by
  have h₁ : Tether l 0 ((S.beforePass i j).T x) ((S.beforePass i j).T y) :=
    tether_jetRat (congrArg (fun t => (t i).before j) h)
  exact h₁.mul ((S.narrow_edge i j x).tether l)

lemma tether_path (v : (S.profile i).Vertex) :
    Tether l v.val ((S.pathPass i v).T x) ((S.pathPass i v).T y) := by
  induction v using Fin.induction with
  | zero => exact Tether.one _
  | succ j ih =>
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact ih.mul (S.tether_move i h (.inl j))

lemma tether_origin :
    Tether l (S.profile i).word.length ((S.originCable i).T x) ((S.originCable i).T y) := by
  have h₁ : Tether l 0 ((S.lastPass i).T x) ((S.lastPass i).T y) :=
    tether_jetRat (congrArg (fun t => (t i).last) h)
  rw [← add_zero ((S.profile i).word.length : ℤ)]
  exact (S.tether_path i h (Fin.last _)).mul h₁

lemma tether_vertex (v : (S.profile i).Vertex) :
    Tether l (3 * (S.profile i).word.length) ((S.vertexCable i v).T x) ((S.vertexCable i v).T y) := by
  have p := S.tether_path i h v
  erw [vertexCable, T_place, T_place]
  apply ((p.inv.mul (S.tether_origin i h)).mul (p.back _ _)).mono
  have := Nat.lt_succ_iff.mp v.isLt
  omega

lemma tether_aux (k : (S.profile i).Aux) :
    Tether l 2 ((S.auxCable i k).T x) ((S.auxCable i k).T y) := by
  have p : Tether l 1 ((S.auxPass i k).T x) ((S.auxPass i k).T y) :=
    S.tether_move i h (.inr k)
  rw [auxCable, T_place, T_place]
  exact (p.inv.mul (Tether.one _)).mul (p.back _ _)

lemma tether_lane {b} (d : (S.profile i).Desk b) (j) :
    Tether l (S.thickness i) (((S.harness i d).lane j).T x) (((S.harness i d).lane j).T y) := by
  rw [thickness]; push_cast
  cases b with
  | none =>
    cases j
    · exact (S.tether_vertex i h d.1).mono (by omega)
    · exact (S.tether_vertex i h d.2).contra.mono (by omega)
  | some k =>
    cases d
    · exact (Tether.one _).mono (by omega)
    · exact (S.tether_aux i h k).contra.mono (by omega)

end

lemma tether_vertexRoll (v : (S.profile i).Vertex) (D : ℕ)
    (h : (S.forget (le_top : (l:ℕ∞) ≤ ⊤)).app x = (S.forget le_top).app y) :
    Tether l ↑(D * (3 * (S.profile i).word.length))
      (((S.vertexCable i v).roll D).T x) (((S.vertexCable i v).roll D).T y) := by
  push_cast
  exact Cable.tether_roll _ (S.tether_vertex i h v) D

lemma tether_auxRoll (k : (S.profile i).Aux) (D : ℕ)
    (h : (S.forget (le_top : (l:ℕ∞) ≤ ⊤)).app x = (S.forget le_top).app y) :
    Tether l ↑(D * 2)
      (((S.auxCable i k).roll D).T x) (((S.auxCable i k).roll D).T y) := by
  push_cast
  exact Cable.tether_roll _ (S.tether_aux i h k) D

lemma tether_machine (D : ℕ) (hσ : R.σ ^ D = 1)
    {b} (d : (S.profile i).Desk b) {n} (r : ((S.profile i).spec b).shelf (Fin n))
    (h : (S.forget (le_top : (l:ℕ∞) ≤ ⊤)).app x = (S.forget le_top).app y) :
    Tether l ↑(D * S.thickness i)
      ((S.machine i D hσ d r).T x) ((S.machine i D hσ d r).T y) := by
  rw [machine, Harness.T_pack, Harness.T_pack]
  apply r.tether_pack (Int.natCast_nonneg _)
  intro j
  rw [Nat.cast_mul]
  exact Cable.tether_roll _ (S.tether_lane i h d j) D

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
