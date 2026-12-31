module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute

/-!
# MX whiskering and structural matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {M : Machine I} {p q r : Batch M.N}

namespace Rib

@[simp] theorem hom_inv (d : Rib p q) :
    d.hom.seq d.inv = MX.id M p :=
  MX.ext fun _ _ => PktPerm.hom_inv ..

@[simp] theorem inv_hom (d : Rib p q) :
    d.inv.seq d.hom = MX.id M q :=
  MX.ext fun _ _ => PktPerm.inv_hom ..

@[simp] theorem hom_inv_seq (d : Rib p q) (f : MX M p r) :
    d.hom.seq (d.inv.seq f) = f := by rw [← MX.assoc, hom_inv, MX.id_seq]

@[simp] theorem inv_hom_seq (d : Rib p q) (f : MX M q r) :
    d.inv.seq (d.hom.seq f) = f := by rw [← MX.assoc, inv_hom, MX.id_seq]

variable {p' q' r' : Batch M.N}

theorem left_nat (f : MX M p p') :
    (left p).hom.seq f = (f.wl _).seq (left p').hom :=
  MX.ext fun _ _ => PktPerm.left_nat ..

theorem right_nat (f : MX M p p') :
    (right p).hom.seq f = (f.wr _).seq (right p').hom :=
  MX.ext fun _ _ => PktPerm.right_nat ..

theorem braid_left (f : MX M p p') (q) :
    (braid p q).hom.seq (f.wl _) = (f.wr q).seq (braid p' q).hom :=
  MX.ext fun _ _ => PktPerm.braid_left ..

theorem braid_right (p) (f : MX M q q') :
    (braid p q).hom.seq (f.wr _) = (f.wl p).seq (braid p q').hom :=
  MX.ext fun _ _ => PktPerm.braid_right ..

theorem assoc_mid (p) (f : MX M q q') (r) :
    (assoc p q r).hom.seq ((f.wr r).wl p) =
      ((f.wl p).wr r).seq (assoc p q' r).hom :=
  MX.ext fun _ _ => PktPerm.assoc_mid ..

theorem assoc_left (f : MX M p p') (q r) :
    (assoc p q r).hom.seq (f.wr _) =
      ((f.wr q).wr r).seq (assoc p' q r).hom :=
  MX.ext fun _ _ => PktPerm.assoc_left ..

theorem assoc_right (p q) (f : MX M r r') :
    (assoc p q r).hom.seq ((f.wl q).wl p) =
      (f.wl (p.mul q)).seq (assoc p q r').hom :=
  MX.ext fun _ _ => PktPerm.assoc_right ..

end Rib

namespace MX

@[simp] theorem wl_val (f : MX M p q) (r i j) :
    (f.wl r).val i j = (f.val i j).wl (r i) := rfl

@[simp] theorem wl_add (f g : MX M p q) (r) :
    (f+g).wl r = f.wl r + g.wl r :=
  ext fun _ _ => Mat.wl_add ..

@[simp] theorem wl_id (p r) :
    (MX.id M p).wl r = MX.id _ _ :=
  ext fun _ _ => Mat.wl_id ..

theorem wl_seq (f : MX M p q) (g : MX M q r) (s) :
    (f.seq g).wl s = (f.wl s).seq (g.wl s) :=
  ext fun _ _ => Mat.wl_seq ..

def wlMap (r : Batch M.N) : MX M p q →ₗ[ℚ] MX M (r.mul p) (r.mul q) :=
  (AddMonoidHom.mk' (fun f => f.wl r) fun _ _ => wl_add ..).toRatLinearMap

@[simp] theorem wl_zero (r : Batch M.N) :
    (0 : MX M p q).wl r = 0 :=
  map_zero (wlMap r)

@[simp] theorem wr_val (f : MX M p q) (r i j) :
    (f.wr r).val i j = (f.val i j).wr (r i) := rfl

@[simp] theorem wr_add (f g : MX M p q) (r) :
    (f+g).wr r = f.wr r + g.wr r :=
  ext fun _ _ => Mat.wr_add ..

@[simp] theorem wr_id (p r) :
    (MX.id M p).wr r = MX.id _ _ :=
  ext fun _ _ => Mat.wr_id ..

theorem wr_seq (f : MX M p q) (g : MX M q r) (s) :
    (f.seq g).wr s = (f.wr s).seq (g.wr s) :=
  ext fun _ _ => Mat.wr_seq ..

def wrMap (r : Batch M.N) : MX M p q →ₗ[ℚ] MX M (p.mul r) (q.mul r) :=
  (AddMonoidHom.mk' (fun f => f.wr r) fun _ _ => wr_add ..).toRatLinearMap

@[simp] theorem wr_zero (r : Batch M.N) :
    (0 : MX M p q).wr r = 0 :=
  map_zero (wrMap r)

@[simp] theorem wl_neg (f : MX M p q) (r) :
    (-f).wl r = -f.wl r :=
  map_neg (wlMap r) f

@[simp] theorem wl_sub (f g : MX M p q) (r) :
    (f-g).wl r = f.wl r - g.wl r :=
  map_sub (wlMap r) f g

@[simp] theorem wl_sum {ι : Type*} (t : Finset ι) (f : ι → MX M p q) (r) :
    (∑ i ∈ t, f i).wl r = ∑ i ∈ t, (f i).wl r :=
  map_sum (wlMap r) f t

@[simp] theorem wl_smul (c : ℚ) (f : MX M p q) (r) :
    (c • f).wl r = c • f.wl r :=
  map_smul (wlMap r) c f

theorem Same.wl {U} {f g : MX M p q} (h : f.Same U g) (r) :
    (f.wl r).Same U (g.wl r) := by
  filter_upwards [h] with i h j
  rw [wl_val, wl_val, h]

@[simp] theorem wr_neg (f : MX M p q) (r) :
    (-f).wr r = -f.wr r :=
  map_neg (wrMap r) f

@[simp] theorem wr_sub (f g : MX M p q) (r) :
    (f-g).wr r = f.wr r - g.wr r :=
  map_sub (wrMap r) f g

@[simp] theorem wr_sum {ι : Type*} (t : Finset ι) (f : ι → MX M p q) (r) :
    (∑ i ∈ t, f i).wr r = ∑ i ∈ t, (f i).wr r :=
  map_sum (wrMap r) f t

@[simp] theorem wr_smul (c : ℚ) (f : MX M p q) (r) :
    (c • f).wr r = c • f.wr r :=
  map_smul (wrMap r) c f

theorem Same.wr {U} {f g : MX M p q} (h : f.Same U g) (r) :
    (f.wr r).Same U (g.wr r) := by
  filter_upwards [h] with i h j
  rw [wr_val, wr_val, h]

end MX

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
