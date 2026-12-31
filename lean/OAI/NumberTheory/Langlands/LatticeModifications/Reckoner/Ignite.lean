module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
import OAI.NumberTheory.Langlands.TensorFunctorComposition

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac

variable {N M : Ac.{0}} [Tensor N] [Tensor M] {Y : N}
variable {r : N → ℝ} {s : M → ℝ}

theorem map_open (F : STFun N M) (rk : ∀ X, s (F X) = r X)
    {v : Spigot Y} (h : Fire.Open r v) : Fire.Open s (v.map F) := by
  obtain ⟨_,w,q,⟨u,hq⟩,hr,rfl⟩ := h
  refine ⟨_,w.map F,F.map q,⟨F.map u, by rw [← F.map_seq, hq, F.map_aid]⟩, hr.map F rk, ?_⟩
  simp only [Spigot.post, Spigot.map, F.map_seq, Mor.seq_assoc]
  congr 1
  rw [show (F.mul _ _).inv ≫ₐ F.map q ▷ₐ F w.carrier =
    F.map (q ▷ₐ w.carrier) ≫ₐ (F.mul ..).inv from ?_]
  apply (F.mul Y w.carrier).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, F.mul_nat_right, IsoA.inv_hom_seq, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem split_open {v : Spigot Y} (h : Fire.Open r v) {Z} {q : Mor Y Z} (hq : ∃ g, g ≫ₐ q = aid _) :
    Fire.Open r (v.post q) := by
  obtain ⟨_,w,p,⟨u,hp⟩,hr,rfl⟩ := h
  obtain ⟨g,e⟩ := hq
  refine ⟨_,w,p ≫ₐ q,⟨g ≫ₐ u,?_⟩,hr,?_⟩
  · rw [Mor.seq_assoc, ← Mor.seq_assoc u, hp, Mor.aid_seq]
    exact e
  · simp only [Spigot.post, Mor.seq_assoc, wr_seq]

theorem post_open {v : Spigot Y} (h : Fire.Open r v) {Z} {q : Mor Y Z} (hq : q.IsIso) :
    Fire.Open r (v.post q) :=
  split_open h ⟨hq.iso.inv,hq.iso.inv_hom⟩

theorem supply_open (h : Spigot.Supply r) (Y : N) : ∃ v : Spigot Y, Fire.Open r v := by
  obtain ⟨v,hv⟩ := h Y
  exact ⟨_,Y,v,aid Y,⟨aid Y,Mor.aid_seq _⟩,hv,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
