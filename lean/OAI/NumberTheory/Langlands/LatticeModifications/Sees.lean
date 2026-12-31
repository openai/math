module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.StorageCountable
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Successive insertions and joins -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Apron.Sees

variable {N C : Ac} [Tensor N] {P : Apron N} {F : AF N C}
  {A : Active F} {x a b c : N}

theorem join (f : Mor (a ⊗ₒ b) c)
    {g} (h : P.Sees A (F.map ((tAssoc x a b).hom ≫ₐ x ◁ₐ f)) g) :
    A.wr (F.map (P.step x a).hom) b ≫ₐ
      F.map (P.step (x ⊗ₒ a) b).hom ≫ₐ g =
    F.map ((tAssoc (P.plug x) a b).hom ≫ₐ (P.plug x) ◁ₐ f) ≫ₐ
      F.map (P.step x c).hom := by
  unfold Sees at h
  change _ ≫ₐ F.map ((P.cut _ _).hom ≫ₐ (P.fit _).hom) ≫ₐ _ = _
  rw [A.wr_passive, F.map_seq, Mor.seq_assoc, ← h, A.wl_passive]
  simp only [← F.map_seq]
  apply congrArg
  dsimp only [step, cut, tRight, AF.iso, IsoA.trans_hom, IsoA.symm_hom]
  rw [wr_seq, Mor.seq_assoc,
    Mor.seq_assoc ((P.fit (x ⊗ₒ a)).inv ▷ₐ b), ← Mor.seq_assoc ((P.fit (x ⊗ₒ a)).hom ▷ₐ b),
    ← wr_seq, IsoA.hom_inv]
  strings

end Apron.Sees

namespace PIT.Rollout

open Supply Filter

variable [Tools] {I : Type} (M : Machine I) (i : I)
  (s : Pkt (M.N i) Grade)

local notation "B" => M.bench i
local notation "R" => M.R i

theorem swap_ray' (a x) {p q} (g : Mat R (B).A p q) :
    (B).A.wr (ray M i s x g) a ≫ₐ (B).F.map (step M i s x a q).hom =
      (B).F.map (step M i s x a p).hom ≫ₐ ray M i s (Column.plus x a) g := by
  have z : ∀ᶠ r in (B).S.tails, Held M i r g := eventually_all.mpr fun _ =>
    eventually_all.mpr fun _ => (B).s.eventually_supports _
  obtain ⟨r,hr,h⟩ := ((B).S.eventually_tiny.and z).exists
  have b : (B).S.Bank rᶜ := by simpa using (B).S.bank_top.sdiff hr
  exact swap_ray M i s a x g b (by simpa using h)

theorem step_join (x : Atom (M.N i) Grade) (p)
    {a b c} (f : Mor (a ⊗ₒ b) c) :
    (B).A.wr ((B).F.map (step M i s x a p).hom) b ≫ₐ
      (B).F.map (step M i s (Column.plus x a) b p).hom ≫ₐ
      edge M i s (add M i x.g ((B).F.map ((tAssoc ..).hom ≫ₐ x.aux ◁ₐ f))) p =
    (B).F.map ((tAssoc ..).hom ≫ₐ w M i s x p ◁ₐ f) ≫ₐ
      (B).F.map (step M i s x c p).hom :=
  Apron.Sees.join f (sees_add M i s x.g p _)

theorem step_unit (x : Atom (M.N i) Grade) (p)
    {a} (f : Mor a (tUnit _)) :
    (B).F.map (step M i s x a p).hom ≫ₐ
      edge M i s (add M i x.g ((B).F.map (x.aux ◁ₐ f ≫ₐ (tRUnit _).hom))) p =
    (B).F.map (w M i s x p ◁ₐ f ≫ₐ (tRUnit _).hom) := by
  simpa only [(B).A.wl_passive, ← (B).F.map_seq] using
    (step_out M i s x p ((B).F.map f)).symm

theorem step_push (x : Atom (M.N i) Grade) (p)
    {a b} (f : Mor a b) :
    (B).F.map (w M i s x p ◁ₐ f) ≫ₐ (B).F.map (step M i s x b p).hom =
    (B).F.map (step M i s x a p).hom ≫ₐ
      edge M i s (add M i x.g ((B).A.wl x.aux ((B).F.map f))) p := by
  rw [← (B).A.wl_passive]
  exact step_add ..

end PIT.Rollout
end OAI.NumberTheory.Langlands.LatticeModifications
