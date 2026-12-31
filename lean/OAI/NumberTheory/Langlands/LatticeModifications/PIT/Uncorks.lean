module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Slotwise currying calculus

Certain transitions *represent* inbound arrows from packets confined
to a designated set of slots. We record this as a property
`MX.Uncorks`. Its stability under adding stays-on-those-slots packets
is built into the definition, giving convenient compositionality for
the ABI. Natural up to a.e. equality, respecting arbitrary storage
regions. Eventually proved for release matrices (from a disjoint set
of slots).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {M : Machine I} {p q r s : Batch M.N}

variable {U : UFrame I} {y : Finset ℕ}

namespace MX

structure CoreBeta (U : UFrame I) (y : Finset ℕ) (f : MX M p q) : Prop where
  uses {a} : f.Uses U a
  cancel {z : Batch M.N} (hz : z.Stays U y) {h k : MX M z p} :
    (h.seq f).Same U (k.seq f) → h.Same U k
  factor {z : Batch M.N} (hz : z.Stays U y) (h : MX M z q) :
    ∃ k : MX M z p, (k.seq f).Same U h
  reflects {z : Batch M.N} (hz : z.Stays U y) {k : MX M z p} {a} :
    (k.seq f).Uses U a → k.Uses U a

structure Uncorks (U : UFrame I) (y : Finset ℕ) (f : MX M p q) : Prop extends CoreBeta U y f where
  stable {z : Batch M.N} : z.Stays U y → CoreBeta U y (f.wr z)

namespace CoreBeta

variable {f : MX M p q}

lemma congr (a : CoreBeta U y f) {g : MX M p q} (e : f.Same U g) :
    CoreBeta U y g where
  uses := a.uses.congr e
  cancel hz _ _ h := a.cancel hz (((Same.refl _).seq e).trans (h.trans ((Same.refl _).seq e.symm)))
  factor hz h :=
    let ⟨k,hk⟩ := a.factor hz h
    ⟨k, ((Same.refl _).seq e.symm).trans hk⟩
  reflects hz _ _ h := a.reflects hz (h.congr ((Same.refl _).seq e.symm))

lemma seq (a : CoreBeta U y f) {g : MX M q r} (b : CoreBeta U y g) :
    CoreBeta U y (f.seq g) where
  uses := a.uses.seq b.uses
  cancel hz _ _ h := a.cancel hz (b.cancel hz (by rwa [assoc, assoc]))
  factor hz h := by
    obtain ⟨k,hk⟩ := b.factor hz h
    obtain ⟨l,hl⟩ := a.factor hz k
    exact ⟨l, by rw [← assoc]; exact (hl.seq (.refl _)).trans hk⟩
  reflects hz _ _ h := a.reflects hz (b.reflects hz (by rwa [assoc]))

lemma of_inverse (g : MX M q p)
    (fg : (f.seq g).Same U (.id _ _)) (gf : (g.seq f).Same U (.id _ _))
    (u : ∀ a, f.Uses U a) (v : ∀ a, g.Uses U a) : CoreBeta U y f := by
  have post {z} (h : MX M z p) : ((h.seq f).seq g).Same U h := by
    simpa only [assoc, seq_id] using (Same.refl h).seq fg
  exact {
    uses := u _
    cancel := fun _ _ _ h => (post _).symm.trans ((h.seq (.refl _)).trans (post _))
    factor := fun _ h => ⟨h.seq g,
      by simpa only [assoc, seq_id] using (Same.refl h).seq gf⟩
    reflects := fun _ _ _ h => (h.seq (v _)).congr (post _)
  }

end CoreBeta

namespace Uncorks
variable {f : MX M p q}

lemma congr (a : Uncorks U y f) {g : MX M p q} (e : f.Same U g) :
    Uncorks U y g where
  toCoreBeta := a.toCoreBeta.congr e
  stable t := (a.stable t).congr (e.wr _)

lemma seq (a : Uncorks U y f) {g : MX M q r} (b : Uncorks U y g) :
    Uncorks U y (f.seq g) where
  toCoreBeta := a.toCoreBeta.seq b.toCoreBeta
  stable t := by rw [wr_seq]; exact (a.stable t).seq (b.stable t)

lemma of_inverse (g : MX M q p)
    (fg : (f.seq g).Same U (.id _ _)) (gf : (g.seq f).Same U (.id _ _))
    (u : ∀ a, f.Uses U a) (v : ∀ a, g.Uses U a) : Uncorks U y f where
  toCoreBeta := .of_inverse g fg gf u v
  stable {z} _ := .of_inverse (g.wr z)
    (by simpa only [wr_seq, wr_id] using fg.wr z)
    (by simpa only [wr_seq, wr_id] using gf.wr z)
    (fun a => (u a).wr _) (fun a => (v a).wr _)

lemma id : Uncorks U y (.id M p) :=
  .of_inverse (.id _ _) (by rw [id_seq]) (by rw [id_seq])
    (fun _ => uses_id) (fun _ => uses_id)

end Uncorks
end MX

lemma Rib.uncorks_hom (d : Rib p q) : d.hom.Uncorks U y :=
  .of_inverse d.inv (by rw [d.hom_inv]) (by rw [d.inv_hom])
    (fun _ => d.uses_hom) (fun _ => d.uses_inv)

lemma Rib.uncorks_inv (d : Rib p q) : d.inv.Uncorks U y :=
  .of_inverse d.hom (by rw [d.inv_hom]) (by rw [d.hom_inv])
    (fun _ => d.uses_inv) (fun _ => d.uses_hom)

namespace MX

variable {f : MX M p q}

lemma Uncorks.of_stable
    (a : ∀ {z : Batch M.N}, z.Stays U y → CoreBeta U y (f.wr z)) :
    Uncorks U y f where
  stable := a
  toCoreBeta := by
    have h := (Rib.right p).uncorks_inv.toCoreBeta.seq ((a Batch.stays_unit).seq
      (Rib.right q).uncorks_hom.toCoreBeta)
    rwa [← Rib.right_nat, Rib.inv_hom_seq] at h

lemma Uncorks.wr (a : Uncorks U y f) (t : r.Stays U y) :
    Uncorks U y (f.wr r) where
  toCoreBeta := a.stable t
  stable {z} u := by
    have h := (Rib.assoc p r z).uncorks_hom.toCoreBeta.seq (a.stable (t.mul u))
      |>.seq (Rib.assoc q r z).uncorks_inv.toCoreBeta
    rwa [Rib.assoc_left, assoc, Rib.hom_inv, seq_id] at h

lemma Uncorks.wl (a : Uncorks U y f) (t : r.Stays U y) :
    Uncorks U y (f.wl r) := by
  have h := (Rib.braid p r).uncorks_inv.seq ((a.wr t).seq (Rib.braid q r).uncorks_hom)
  rwa [← Rib.braid_left, Rib.inv_hom_seq] at h

lemma Uncorks.project (a : Uncorks U y f) {g : MX M r s}
    (b : Uncorks U y g) (t : p.Stays U y) (h : MX M q s) :
    ∃ k : MX M p r, (k.seq g).Same U (f.seq h) ∧
      ∀ i, h.Uses U i → k.Uses U i := by
  obtain ⟨k,eq⟩ := b.factor t (f.seq h)
  exact ⟨k, eq, fun _ hh => b.reflects t ((a.uses.seq hh).congr eq.symm)⟩

end MX
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
