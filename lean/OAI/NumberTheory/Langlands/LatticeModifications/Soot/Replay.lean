module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Gram.Spark
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Hearing literal rows

Yearly authentication lemmas for the staves.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply

open Needle Strings

variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {ρ : K → ℝ} {F : Badges} {d : Badges → ℕ+}

namespace Stave.Sound

section
variable {k : Key m} {s : Stave m d} (h : s.Sound ρ F k)
include h

public theorem ready {j} (hj : j ∈ F.powerset) :
    Ready (d j) ρ (m.duo {j} j) := by
  obtain ⟨_, b, -⟩ := h.channels hj
  exact (s.packet j).ready (h.fresh hj) (h.small hj) b

public theorem push {N : Ac.{0}} [Tensor N] {G : TFun K N} {g : Chart m G}
    {σ : N → ℝ} (r : ∀ X, σ (G X) = ρ X) (q : g.Quotient F) :
    (s.cast g).Sound σ F (k.cast g) where
  fresh hj := ((h.fresh hj).map G.toSTFun).post _ _
    (q.split (Finset.mem_powerset.mp hj))
  small hj := (r _).trans (h.small hj)
  channels := by
    intro j hj
    obtain ⟨c, o, a, b⟩ := h.channels hj
    refine ⟨_, o.zoom G.toSTFun (g.π j), ?_, ?_⟩
    · exact (congrArg G.map a).trans (Packet.e_mapChannels ..).symm
    · unfold Stave.cast
      dsimp only
      rw [b]
      rfl

lemma spark (j) (hj : j ∈ F.powerset) : s.gram.Spark j (k.e {j} j) := by
  obtain ⟨c, o, a, b⟩ := h.channels hj
  change Channels _ (s.gram.notch j).X (m.car {j}) at c
  change _ = c.e 0 at a
  change c.Code (m.turn {j} j false) (m.turn {j} j true) (s.gram.notch j).line at o
  have p : (s.gram.notch j).proj = c.proj := b
  constructor
  · unfold Gram.projOne
    rw [p]
    exact (c.coreChange (s.gram.one j)).iso.hom_isIso
  · intro i
    rw [p, a, Channels.e, Mor.seq_assoc, c.inl_proj]
    by_cases z : i = 0
    · simp [z]
    · simp [z, Ne.symm z]
  · intro i
    rw [p]
    exact (o.base_proj i).symm
  · intro i
    rw [p]
    apply c.ext_out
    intro j
    rw [raₐ% o.row, ← wl_seq, c.inl_proj]
    by_cases z : i = 0
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl, Mor.seq_sum,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ _), raₐ% c.inl_proj,
        ite_eq_left rfl, Mor.aid_seq]
      · simp
      · intro b _ n
        rw [raₐ% c.inl_proj, ite_eq_right (Ne.symm n), Mor.zero_seq]
    · simp [z, Ne.symm z]

variable {M : Ac.{0}} (L : AF K M)

omit h [Tensor K] in
lemma bip_zero {X Y : K} {Z : M} {f : Mor Z (L (bip X Y))} :
    f = 0 ↔ f ≫ₐ L.map bip.fst = 0 ∧ f ≫ₐ L.map bip.snd = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨a, b⟩
    apply (L.bipIso X Y).hom_isIso.cancel_right.mp
    exact bip.ext_in (by simp [a]) (by simp [b])

lemma align (v : m.Valid F) (q : k.Good F) {c : Cell Badge} (u : c.Fits F)
    {Z : M} (f : Mor Z (L (m.cell c).col)) :
    Raster.Aligned (s.gram.entry L c) (s.gram.unwrap L c f) ↔ f ≫ₐ L.map (k.test c) = 0 := by
  have g := Gram.Spark.glint _ v u.grains k.e h.spark fun j hj =>
    (q.move (cat_sdiff (Finset.singleton_subset_iff.mpr hj)) u.grains
      (Finset.mem_singleton_self _)).e.symm
  rw [g.aligned_iff, Key.test, bip_zero]
  simp only [Mor.seq_assoc, ← L.map_seq, bip.lift_fst, bip.lift_snd]
  refine and_congr Iff.rfl ?_
  change (∀ p, f ≫ₐ L.map (k.watch c p) = 0) ↔ _
  constructor
  · intro z
    exact Gram.proj_ext _ fun p => by
      rw [Mor.seq_assoc, ← L.map_seq, bipro.lift_proj, z, Mor.zero_seq]
  · intro z p
    rw [← bipro.lift_proj (k.watch c) p, L.map_seq, ← Mor.seq_assoc, z, Mor.zero_seq]

end

variable {w : Weave K Badge} {k : Key w.toMill} {s : Stave w.toMill d}
variable (h : s.Sound ρ F k) (t : Strict w k F)
include h t

public theorem observed {M : Ac.{0}} (L : AF K M)
    (after : ∀ {c : Cell Badge}, c.Fits F → ∀ {Z} (f : Mor Z (L (w.cell c).col)),
      f ≫ₐ L.map (k.test c) = 0 → f ≫ₐ L.map (w.retract c) ≫ₐ L.map (w.inc c) = f) :
    Gram.Observed (w := w) s.gram L F := by
  have v := t.valid.toValid
  refine Gram.observed _ _ t.valid (fun u => Gram.Spark.covers _ v k.e h.spark u) ?_
    (fun {_} u {_} _ z => after u _ ((h.align _ v t.good u _).mp z))
  intro c u Z f
  rw [h.align _ v t.good u, Mor.seq_assoc, ← L.map_seq, t.solves u]
  simp

public theorem traced : Gram.Traced (w := w) s.gram F :=
  Gram.traced _ t.valid (fun u => Gram.Spark.covers _ t.valid.toValid k.e h.spark u)
    (h.observed t _ fun {_} u {_} f => t.factor u f)

end Stave.Sound

lemma proj_eq {N : Ac.{0}} {ι : Type} [Finite ι] {X Y : ι → N} (e : X = Y) (i : ι) :
    ArrowEq (bipro.proj X i) (bipro.proj Y i) := by subst Y; exact .rfl

public theorem replaced_flat {B : Bench} {H : Heart} {e : B.Eye H} {G : TFun K B.N}
    {g : Chart m G} {t : Request m} {r : Repair g} (h : Replaced e ρ t r)
    (gf : g.weave.Flat t.stock) : r.weave.Flat t.stock := by
  intro A a i
  let c : Cell Badge := ⟨A, ∅⟩
  have u : ArrowEq r.weave.r.book.unit g.weave.r.book.unit :=
    ArrowEq.seq .rfl (h.keeps.carrier.unit.map G.toAF)
  have p : (r.weave.cell c).X = (g.weave.cell c).X :=
    congrArg (fun X => fun _ => g.weave.b.v A ⊗ₒ X) u.tgt
  have v : c.Fits t.stock := ⟨a, Finset.empty_subset _, fun f => (Finset.notMem_empty _ f).elim⟩
  exact ((h.again.inc v (Finset.empty_subset _)).seq (proj_eq p i)).trans <|
    (gf A a i).trans (ArrowEq.seq .rfl (u.symm.wl rfl))

end
end OAI.NumberTheory.Langlands.LatticeModifications.Soot
