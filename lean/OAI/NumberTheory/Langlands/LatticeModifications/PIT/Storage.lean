module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Storage regions of MX
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {p q r : Batch M.N} {i : I}

namespace Guard

/-- Support in a storage region as a guard. Its OK predicate is Uses. -/
def ofRegion (a : Region M) : Guard M :=
  ⟨fun i _ _ _ f => (M.bench i).s.Supports (a i) f.arr⟩

variable (a : Region M)

theorem ofRegion_safe {X Y} {f : (M.bench i).Arr X Y}
    (h : (M.bench i).s.Supports (a i) f) :
    (ofRegion a).Safe i f :=
  h.seq ((M.bench i).s.supports_passive ..)

theorem ofRegion_clear {X Y} (e : IsoA X Y) : (ofRegion a).Clear i e :=
  ⟨ofRegion_safe _ ((M.bench i).s.supports_passive ..),
    ofRegion_safe _ ((M.bench i).s.supports_passive ..)⟩

private theorem supports_smul {X Y} {f : (M.bench i).Arr X Y}
    (h : (M.bench i).s.Supports (a i) f) (c : ℚ) :
    (M.bench i).s.Supports (a i) (c • f) := by
  have key (m) : (M.bench i).s.move m (c • f) = c • (M.bench i).s.move m f :=
    map_smul ((M.bench i).s.moveAdd m X Y).toRatLinearMap c f
  intro m n e
  rw [key,key,h e]

open Stored.Supports in
theorem coherent_ofRegion : (ofRegion a).Coherent i where
  id _ := ofRegion_safe a ((M.bench i).s.supports_aid ..)
  assoc _ _ _ := ofRegion_clear ..
  braid _ _ := ofRegion_clear ..
  left _ := ofRegion_clear ..
  right _ := ofRegion_clear ..
  zero _ _ _ := (M.bench i).s.supports_zero ..
  add := fun h k => Stored.Supports.add h k
  smul := fun h c => supports_smul a h c
  seq := fun h k _ =>
    seq h (seq (wr k _) ((M.bench i).s.supports_passive ..))
  whisk := fun h _ =>
    seq (wl h _) ((M.bench i).s.supports_passive ..)

theorem good_ofRegion : (ofRegion a).Good U :=
  .of_forall fun _ => coherent_ofRegion _

end Guard

open Guard

variable {a b : Region M}

namespace MX

theorem uses_zero : (0 : MX M p q).Uses U a :=
  OK.zero (good_ofRegion _)

theorem uses_id : (MX.id M p).Uses U a :=
  (good_ofRegion _).id _

namespace Uses

variable {f g : MX M p q}

theorem add (h : f.Uses U a) (k : g.Uses U a) : (f + g).Uses U a :=
  OK.add (good_ofRegion _) h k

theorem seq {g : MX M q r} (h : f.Uses U a) (k : g.Uses U a) :
    (f.seq g).Uses U a :=
  OK.seq (good_ofRegion _) h k

theorem smul (h : f.Uses U a) (c : ℚ) : (c • f).Uses U a :=
  OK.smul (good_ofRegion _) h c

theorem wl (h : f.Uses U a) (r) : (f.wl r).Uses U a :=
  OK.wl (good_ofRegion _) h r

theorem wr (h : f.Uses U a) (r) : (f.wr r).Uses U a :=
  OK.wr (good_ofRegion _) h r

theorem congr (h : f.Uses U a) (e : f.Same U g) : g.Uses U a :=
  OK.congr (G := ofRegion a) h e

theorem mono (h : f.Uses U a) (e : ∀ᶠ i in U.f, a i ≤ b i) :
    f.Uses U b := by
  filter_upwards [h,e] with i h e j k l using (h ..).mono e

theorem inf (h : f.Uses U a) (k : f.Uses U b) :
    f.Uses U (fun i => a i ⊓ b i) := by
  filter_upwards [h,k] with i h k j x y using (h ..).inf (k ..)

theorem interchange {s} {g : MX M r s} (h : f.Uses U a) (k : g.Uses U b)
    (d : ∀ᶠ i in U.f, Disjoint (a i) (b i)) :
    ((f.wr r).seq (g.wl q)).Same U ((g.wl p).seq (f.wr s)) := by
  filter_upwards [h,k,d] with i h k d j
  simp only [seq_val, wr_val, wl_val]
  apply Mat.Commute.interchange
  exact fun _ _ _ _ => (h ..).commute (k ..) d

end Uses
end MX

namespace Rib

theorem guarded_ofRegion (d : Rib p q) : d.Guarded (ofRegion a) U :=
  .of_forall fun _ _ => ofRegion_clear ..

theorem uses_hom (d : Rib p q) : d.hom.Uses U a :=
  d.guarded_ofRegion.hom (good_ofRegion _)

theorem uses_inv (d : Rib p q) : d.inv.Uses U a :=
  d.guarded_ofRegion.inv (good_ofRegion _)

end Rib

private theorem tiny_family {S : Store} {J : Type} [Finite J]
    (P : J → S.Region → Prop) (h : ∀ j, ∃ x, S.Tiny x ∧ P j x)
    (m : ∀ j x y, P j x → x ≤ y → P j y) :
    ∃ x, S.Tiny x ∧ ∀ j, P j x := by
  let := Fintype.ofFinite J
  choose x t hx using h
  refine ⟨Finset.univ.sup x, ?_, fun j => m j _ _ (hx j) (Finset.le_sup (Finset.mem_univ j))⟩
  exact Finset.sup_induction S.tiny_bot (fun _ e _ => S.tiny_sup e) (fun j _ => t j)

theorem MX.tiny (f : MX M p q) :
    ∃ a : Region M, (∀ i, (M.bench i).S.Tiny (a i)) ∧ f.Uses U a := by
  have h (i) := tiny_family
    (fun (j : M.Mask i × (p i).idx × (q i).idx) x =>
      (M.bench i).s.Supports x ((f.val i j.1).at j.2.1 j.2.2).arr)
    (fun _ => (M.bench i).s.exists_tiny _) (fun _ _ _ => Stored.Supports.mono)
  choose a t h using h
  exact ⟨a,t,.of_forall fun i j k l => h i (j,k,l)⟩

variable {D ι : Type} [AddCommGroup D] {L : Loom M D ι}

theorem Loom.uses {b p q f} (h : L.program.Go b p q f) : f.Uses L.U L.region :=
  h.guard (good_ofRegion _) fun i => i.2.1

theorem Loom.legal (g : L.guard.Good L.U) {b p q f} (h : L.program.Go b p q f) :
    L.Legal f := ⟨uses h,h.guard g fun i => i.2.2⟩

namespace Loom

def Pass (L : Loom M D ι) (p q : Sheet M.N D) (d : Rib p.box q.box) :=
  L.program.Go false p q d.hom ∧ L.program.Go false q p d.inv

variable (g : L.guard.Good L.U)
include g

theorem pass {p q} {d} (h : p.tag = q.tag) (hd : d.Guarded L.guard L.U) :
    L.Pass p q d :=
  ⟨.invited ⟨.static h d.static_hom, d.uses_hom, hd.hom g⟩,
   .invited ⟨.static h.symm d.static_inv, d.uses_inv, hd.inv g⟩⟩

theorem braid (p q) : L.Pass (p*q) (q*p) (Rib.braid p.box q.box) :=
  pass g (add_comm ..) (Rib.guarded_braid g _ _)

theorem assoc (p q r) : L.Pass (p*q*r) (p*(q*r)) (Rib.assoc p.box q.box r.box) :=
  pass g (add_assoc ..) (Rib.guarded_assoc g _ _ _)

theorem left (p) : L.Pass (1*p) p (Rib.left p.box) :=
  pass g (zero_add ..) (Rib.guarded_left g _)

theorem right (p) : L.Pass (p*1) p (Rib.right p.box) :=
  pass g (add_zero ..) (Rib.guarded_right g _)

theorem wr {b p q r f} (h : L.program.Go b p q f)
    (hp : L.OK p) (hq : L.OK q) (hr : L.OK r)
    (sp : L.OK (r*p)) (sq : L.OK (r*q)) :
    L.program.Go b (p*r) (q*r) (f.wr r.box) := by
  rw [← MX.seq_id (f.wr _), ← Rib.hom_inv (Rib.braid q.box r.box),
    ← MX.assoc, ← Rib.braid_left]
  have w := Program.Go.wl hp hq hr h
  have v := Program.Go.seq sq (Program.Go.seq sp (braid g p r).1 w) (braid g q r).2
  simpa using v

end Loom

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
