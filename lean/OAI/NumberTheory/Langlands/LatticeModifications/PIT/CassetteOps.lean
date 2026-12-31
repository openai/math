module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute

/-! # Tape equations. Mirrors `MX` and `RibRules`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {p q r s : Batch M.N}

namespace Tape

theorem id_val (M : Machine I) (p i) :
    (Tape.id M p).val i = Mat.id _ _ _ := rfl

@[simp] theorem seq_val (f : Tape M p q) (g : Tape M q r) (i) :
    (f.seq g).val i = (f.val i).seq (g.val i) := rfl

@[simp] theorem id_seq (f : Tape M p q) : (id M p).seq f = f :=
  ext fun _ => Mat.id_seq _

@[simp] theorem seq_id (f : Tape M p q) : f.seq (id M q) = f :=
  ext fun _ => Mat.seq_id _

@[simp] theorem assoc (f : Tape M p q) (g : Tape M q r) (h : Tape M r s) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  ext fun _ => Mat.seq_assoc ..

variable {U : UFrame I}

namespace Same
variable {f f' g g' : Tape M p q}

@[refl] theorem refl (f : Tape M p q) : f.Same U f :=
  .of_forall fun _ => rfl

@[symm] theorem symm (h : f.Same U g) : g.Same U f := by
  filter_upwards [h] with i h using h.symm

@[trans] theorem trans (h : f.Same U g) (h' : g.Same U g') : f.Same U g' := by
  filter_upwards [h, h'] with i a b using a.trans b

instance : Trans (Same (p := p) (q := q) U) (Same (M := M) U) (Same U) :=
  ⟨trans⟩

theorem seq {g g' : Tape M q r} (hf : f.Same U f') (hg : g.Same U g') :
    (f.seq g).Same U (f'.seq g') := by
  filter_upwards [hf, hg] with i a b
  rw [seq_val, seq_val, a, b]

end Same

end Tape

namespace Rib

@[simp] theorem band_rewind (d : Rib p q) :
    d.band.seq d.rewind = Tape.id M p :=
  Tape.ext fun _ => PktPerm.hom_inv ..

@[simp] theorem rewind_band (d : Rib p q) :
    d.rewind.seq d.band = Tape.id M q :=
  Tape.ext fun _ => PktPerm.inv_hom ..

@[simp] theorem band_rewind_seq (d : Rib p q) (f : Tape M p r) :
    d.band.seq (d.rewind.seq f) = f := by rw [← Tape.assoc, band_rewind, Tape.id_seq]

@[simp] theorem rewind_band_seq (d : Rib p q) (f : Tape M q r) :
    d.rewind.seq (d.band.seq f) = f := by rw [← Tape.assoc, rewind_band, Tape.id_seq]

variable {p' q' r' : Batch M.N}

theorem band_left_nat (f : Tape M p p') :
    (left p).band.seq f = (f.wl _).seq (left p').band :=
  Tape.ext fun _ => PktPerm.left_nat ..

theorem band_right_nat (f : Tape M p p') :
    (right p).band.seq f = (f.wr _).seq (right p').band :=
  Tape.ext fun _ => PktPerm.right_nat ..

theorem band_braid_left (f : Tape M p p') (q) :
    (braid p q).band.seq (f.wl _) = (f.wr q).seq (braid p' q).band :=
  Tape.ext fun _ => PktPerm.braid_left ..

theorem band_braid_right (p) (f : Tape M q q') :
    (braid p q).band.seq (f.wr _) = (f.wl p).seq (braid p q').band :=
  Tape.ext fun _ => PktPerm.braid_right ..

theorem band_assoc_mid (p) (f : Tape M q q') (r) :
    (assoc p q r).band.seq ((f.wr r).wl p) =
      ((f.wl p).wr r).seq (assoc p q' r).band :=
  Tape.ext fun _ => PktPerm.assoc_mid ..

theorem band_assoc_left (f : Tape M p p') (q r) :
    (assoc p q r).band.seq (f.wr _) =
      ((f.wr q).wr r).seq (assoc p' q r).band :=
  Tape.ext fun _ => PktPerm.assoc_left ..

theorem band_assoc_right (p q) (f : Tape M r r') :
    (assoc p q r).band.seq ((f.wl q).wl p) =
      (f.wl (p.mul q)).seq (assoc p q r').band :=
  Tape.ext fun _ => PktPerm.assoc_right ..

end Rib

namespace Tape

@[simp] theorem wl_val (f : Tape M p q) (r i) :
    (f.wl r).val i = (f.val i).wl (r i) := rfl

@[simp] theorem wl_id (p r) :
    (Tape.id M p).wl r = Tape.id _ _ :=
  ext fun _ => Mat.wl_id ..

theorem wl_seq (f : Tape M p q) (g : Tape M q r) (s) :
    (f.seq g).wl s = (f.wl s).seq (g.wl s) :=
  ext fun _ => Mat.wl_seq ..

@[simp] theorem wr_val (f : Tape M p q) (r i) :
    (f.wr r).val i = (f.val i).wr (r i) := rfl

@[simp] theorem wr_id (p r) :
    (Tape.id M p).wr r = Tape.id _ _ :=
  ext fun _ => Mat.wr_id ..

theorem wr_seq (f : Tape M p q) (g : Tape M q r) (s) :
    (f.seq g).wr s = (f.wr s).seq (g.wr s) :=
  ext fun _ => Mat.wr_seq ..

theorem Same.wl {U} {f g : Tape M p q} (h : f.Same U g) (r) :
    (f.wl r).Same U (g.wl r) := by
  filter_upwards [h] with i h
  rw [wl_val, wl_val, h]

theorem Same.wr {U} {f g : Tape M p q} (h : f.Same U g) (r) :
    (f.wr r).Same U (g.wr r) := by
  filter_upwards [h] with i h
  rw [wr_val, wr_val, h]

end Tape

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
