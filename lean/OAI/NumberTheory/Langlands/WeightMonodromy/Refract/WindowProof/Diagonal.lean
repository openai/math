module

public import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! Splitting evaluated ranges along a source decomposition. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof

open scoped Ac
set_option autoImplicit false

section

variable {C D : Ac} (F : AF C D) [Abel D]
  {ι : Type*} [Fintype ι] {X : ι → C} {Y Z : C}

lemma diag_rank {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length D G)
    (e : IsoA (bipro X) Y) (f : ∀ i, Mor (X i) (X i)) :
    ℓ.rk (F.map (e.inv ≫ₐ bipro.map f ≫ₐ e.hom)) = ∑ i, ℓ.rk (F.map (f i)) := by
  rw [F.map_seq, ℓ.rk_epic_seq (F.map_isIso e.inv_isIso).epic,
    F.map_seq, ℓ.rk_seq_monic _ (F.map_isIso e.hom_isIso).monic,
    ← ℓ.rk_seq_monic _ (F.biproIso X).hom_isIso.monic,
    F.biproIso_natural, ℓ.rk_epic_seq (F.biproIso X).hom_isIso.epic, ℓ.rk_bipro_map]

omit [Abel D] in
lemma diag_zero (e : IsoA (bipro X) Y) (f : ∀ i, Mor (X i) (X i))
    (hf : ∀ i, F.map (f i) = 0) :
    F.map (e.inv ≫ₐ bipro.map f ≫ₐ e.hom) = 0 := by
  have h : F.map (bipro.map f) = 0 := by
    rw [← (F.biproIso X).hom_isIso.cancel_right, F.biproIso_natural, funext hf,
      bipro.map_zero, Mor.seq_zero, Mor.zero_seq]
  rw [F.map_seq, F.map_seq, h, Mor.zero_seq, Mor.seq_zero]

lemma range_sum (u : ∀ i, Mor (X i) Y) (p : ∀ i, Mor Y (X i))
    (tot : ∑ i, p i ≫ₐ u i = aid _) (g : Mor (F Y) (F Z)) :
    g.range = Finset.univ.sup (fun i ↦ (F.map (u i) ≫ₐ g).range) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ Mor.range_seq_le ..)
  rw [Mor.range_le_iff]
  intro x
  have expand : x = (F.map (∑ i, p i ≫ₐ u i)) x := by rw [tot]; simp
  rw [expand, ← Mor.seq_apply, F.map_sum, Mor.sum_seq, Mor.sum_apply]
  refine Sb.sum_mem _ fun i hi ↦ ?_
  rw [F.map_seq, Mor.seq_assoc]
  refine (Finset.le_sup (f := fun i ↦ (F.map (u i) ≫ₐ g).range) hi) ?_
  rw [Mor.seq_apply]
  exact ⟨_,rfl⟩

lemma range_basis (e : IsoA (bipro X) Y) (g : Mor (F Y) (F Z)) :
    g.range = Finset.univ.sup (fun i ↦ (F.map (bipro.incl X i ≫ₐ e.hom) ≫ₐ g).range) := by
  apply range_sum F _ (fun i ↦ e.inv ≫ₐ bipro.proj X i)
  calc
    _ = e.inv ≫ₐ (∑ i, bipro.proj X i ≫ₐ bipro.incl X i) ≫ₐ e.hom := by
      simp only [Mor.sum_seq, Mor.seq_sum, Mor.seq_assoc]
    _ = _ := by rw [bipro.total]; simp

end

open EN

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
  {m k T R : Type} [Finite T] [AddCommGroup T] [Fintype k]
  (v : R → Mor (G.socket.cell T) (G.socket.cell T))

local notation "S" => G.socket

def rowTray (f : k → R) : Mor ((S).cell T) ((S).cell (k → T)) :=
  ∑ j, v (f j) ≫ₐ (S).castMap (Pi.evalAddMonoidHom _ j)

theorem ray_tray [Fintype m] [DecidableEq m] (F : Matrix m k R) (h : ℝ) :
    ray (tray v F) h = Finset.univ.sup fun i ↦ ray (rowTray v (F i)) h := by
  let u (i : m) := Pi.evalAddMonoidHom (fun _ => T) i
  let p (i : m) := AddMonoidHom.single (fun _ => T) i
  have tot : ∑ i, (p i).comp (u i) = AddMonoidHom.id _ := by
    ext y i
    simp [p, u, Pi.single_apply]
  have decomp : tray v F = ∑ i, (S).castMap (p i) ≫ₐ rowTray v (F i) := by
    simp only [rowTray, Mor.seq_sum]; rfl

  unfold ray
  rw [range_sum ((S).W.eval h) (fun i ↦ (S).castMap (u i))
    (fun i ↦ (S).castMap (p i)) (by
      simp_rw [← Socket.castMap_comp]
      rw [← map_sum, tot, Socket.castMap_id])]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  have test (i' : m) : (u i).comp (p i') = if i = i' then AddMonoidHom.id T else 0 := by
    by_cases e : i = i' <;> ext <;> simp [e, u, p]
  rw [← AF.map_seq, decomp, Mor.seq_sum]
  simp_rw [← Mor.seq_assoc, ← Socket.castMap_comp, test]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [Socket.castMap_id]
  · intro j _ e; simp [Ne.symm e]

variable {L : Type} [Finite L] [AddCommGroup L]

def joinLabels (q : k → T →+ L) : (k → T) →+ L :=
  ∑ j, (q j).comp (Pi.evalAddMonoidHom _ j)

omit [Env] [Finite L] [Finite T] in
theorem joinLabels_apply (q : k → T →+ L) (y : k → T) :
    joinLabels q y = ∑ j, q j (y j) := by simp [joinLabels]

/-- An auxiliary piece reads one component of a row by scalar compatibility. -/
theorem push_rowTray (h : ℝ) (f : k → R) (a : T →+ L)
    (q : k → T →+ L)
    (U : Sb ((S).W.eval h ((S).cell L)))
    (eq : ∀ j, U.incl ≫ₐ (S).castAt h a ≫ₐ ((S).W.eval h).map (v (f j)) =
      U.incl ≫ₐ (S).castAt h (q j)) :
    (((S).W.eval h).map (rowTray v f)).push (((S).castAt h a).push U) =
      ((S).castAt h (joinLabels q)).push U := by
  rw [← Mor.seq_push, ← U.range_incl, ← Mor.range_seq, ← Mor.range_seq]
  congr 1
  simp only [rowTray, joinLabels, Socket.castAt, map_sum, Socket.castMap_comp, AF.map_sum,
    AF.map_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Mor.seq_assoc _ _ (((S).W.eval h).map ((S).castMap _)), ← Mor.seq_assoc, eq,
    Mor.seq_assoc]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof
