module

import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Shoal

/-!
# Leases through the mirror

For each positive tick of a mirror, one can display a lease row
by an identification with the minted due, respecting a stated
identification of its source with a generator. We first put this
display in a convenient form and deduce fatness at this tick.

Now suppose the generator is a clip vertex and rows have retaken
displays at retaken vertices. Assuming the dues correspond across
the sample (at the heart level, thus yielding moored rows after
minting), then through the Mirror calibration we have a solution
of the mooring problem for these leases at this tick.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG Supply PIT Emission Cuisine Stand Filter

set_option autoImplicit false


-- Through several layers of defeq on functors.
set_option backward.isDefEq.lazyProjDelta false

section invoice

variable {M : Type} {C D : Type} [SmallCategory C] [SmallCategory D]

/-- Stated source of a lease row. -/
structure Invoice (M : Type) (x : C) where
  row : Row M C
  iso : row.src ≅ x

namespace Invoice

variable {x : C} (c : Invoice M x)

abbrev pay : Row M C :=
  ⟨x,c.row.tgt,fun μ => c.iso.inv ≫ c.row.cash μ⟩

def paid : c.pay ≅ c.row :=
  Row.isoMk c.iso.symm (Iso.refl _) (fun _ => Category.comp_id _)

private theorem display {R S : C ⥤ D} (k : R ≅ S)
    {r : Row M D} (i : c.row.map S ≅ r) {d : D}
    {f : S.obj x ⟶ d} {g : d ⟶ r.src}
    (h : i.hom.src = S.map c.iso.hom ≫ f ≫ g) :
    ∃ j : c.pay.map R ≅ r,
      j.hom.src = (k.hom.app _ ≫ f) ≫ g := by
  refine ⟨c.pay.moveIso k ≪≫ Row.mapIso c.paid S ≪≫ i,?_⟩
  change k.hom.app x ≫ S.map c.iso.inv ≫ i.hom.src = _
  rw [h, ← Category.assoc (S.map _) (S.map _), ← S.map_comp, c.iso.inv_hom_id]
  rw [S.map_id, Category.id_comp, Category.assoc]

end Invoice

end invoice

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {π : (W.bind Z).Reindex U}
variable {F : Face} {m : S.Records}
variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
variable {r : Recipe U (x.lamp m) M}
variable {ℓ : Qty} {b : Batch (x.machine m).N}

section display

variable {v : (bill x U F m).seeds.Obj}
variable {c : Invoice M ((gen x U F m).obj v)}
variable {p : (test x U F m).Packet}
variable {f : Tape (x.machine m) ((bill x U F m).plate v p.val).box b}

private theorem displayed (h : Earns x U m F r Ω c.row v c.iso.hom p ℓ b f)
    (D : Gleaner x U m) (d : D.Good 1) (e : Draw x U F m D)
    {R} (k : R ≅ see x U F m D p) :
    ∃ l, ∃ i : c.pay.map R ≅ (due x U m r Ω ℓ b).map D.up,
      i.hom.src =
        (k.hom.app _ ≫ (take e v p l).hom) ≫ D.up.map (mealMap U (x.lamp m) f) := by
  obtain ⟨l,g⟩ := h
  obtain ⟨i,u⟩ := g D d e
  exact ⟨l,c.display k i u⟩

end display

variable {q : Tracer x π m} {d : Ink x π m} (mrr : Mirror F q d)

theorem inked_good (q : Tracer x π m) (d : Ink x π m) :
    (inked q d).Good 1 := by
  simpa only [one_mul] using d.piled.pull q.scales (by exact one_pos)

/-- Fatness on one tick; no clipping needed. -/
theorem Mirror.rich {t} {v} {c} {u} {f}
    (h : Earns x U m F r Ω c v u (mrr.tick t) ℓ b f)
    (comp : LengthComplete (coeff x U m).C)
    (asm : (due x U m r Ω ℓ b).Assembled Ω) :
    Rich Ω _ ((c.map (dive x π F m).h).map (mrr.radar.read t)) := by
  obtain ⟨_,g⟩ := h
  obtain ⟨i,_⟩ := g _ (inked_good q d) mrr.draw
  exact ⟨_,_,_,_,inked_good q d,comp,asm,⟨(c.moveIso (mrr.ken t) ≪≫ i).symm⟩⟩

/-- A sparse retaking of invoices at landings in a given quiver.
Here with the mirror river mooring its vertex objects. -/
structure Retaking (M : Type) (v : (cgraph x π F m).Obj) where
  ok : L → Prop
  large : ∀ᶠ i in W.f, ok i
  lift i : ok i → (dap x π F m i).ok v
  row i (a : ok i) :
    Invoice M ((gen (yr x π i) (Z i) F (mr π m i)).obj
      ((dap x π F m i).obj v (lift i a)))

variable {v : (cgraph x π F m).Obj}
variable {c : Invoice M ((gen x U F m).obj ((flap x π F m).obj v))}
variable {cs : Retaking M v}

abbrev Retaking.site (cs : Retaking M v) i (a : cs.ok i) :=
  (dap x π F m i).obj v (cs.lift i a)

abbrev Mirror.port (cs : Retaking M v) :=
  trim (mrr.river.moor v) cs.large cs.lift

/-- Mooring problem for lease paid at its stipulated generator. -/
abbrev Mirror.Clears (c : Invoice M ((gen x U F m).obj ((flap x π F m).obj v)))
    (cs : Retaking M v) :=
  Buoyed (c.pay.map (dive x π F m).h) (fun i a => (cs.row i a).pay) (mrr.port cs)

abbrev Mirror.Sampled (c : Invoice M ((gen x U F m).obj ((flap x π F m).obj v)))
    (cs : Retaking M v) (t) :=
  Shoal ((c.pay.map (dive x π F m).h).map (mrr.radar.read t))
    (fun i a => (cs.row i a).pay.map (mrr.radar.wet t i))
    ((mrr.radar.ferry t).sail (mrr.port cs))

abbrev Mirror.Fat (Ω : M) (c : Row M (venue x U F m).C.Obj) :=
  mrr.radar.scan.Fat Ω (c.map (dive x π F m).h)

theorem Mirror.clears (fat : mrr.Fat Ω c.row)
    (s : ∀ᶠ t in atTop, mrr.Sampled c cs t) :
    mrr.Clears c cs :=
  mrr.radar.buoyed s (fat.iso (Row.mapIso c.paid.symm _))

variable {rs : ∀ i, Recipe (Z i) ((yr x π i).lamp (mr π m i)) M} {ℓs : L → Qty}

variable (r rs Ω q d ℓ ℓs b) in
def PaidUp : Prop :=
  ∃ k, Buoyed ((due x U m r Ω ℓ b).map (inked q d).up)
    (fun i _ => (due (yr x π i) (Z i) (mr π m i) (rs i) Ω (ℓs i)
      (b.retake (π.piece i))).map (d.row i).up) (moorYear q d b k)

theorem Mirror.sampled {t f}
    (dry : Earns x U m F r Ω c.row _ c.iso.hom (mrr.tick t) ℓ b f)
    (wet : ∀ᶠ i in W.f, ∀ a u,
      Earns (yr x π i) (Z i) (mr π m i) F (rs i) Ω
        (cs.row i a).row (cs.site i a) (cs.row i a).iso.hom
        (retick (mrr.tick t) i u) (ℓs i) (b.retake (π.piece i))
        (fun j => f (π.piece i j)))
    (paid : PaidUp Ω r ℓ b q d rs ℓs) :
    mrr.Sampled c cs t := by
  obtain ⟨k,paid⟩ := paid
  obtain ⟨l,e,h⟩ := displayed dry _ (inked_good q d) mrr.draw (mrr.ken t)
  obtain ⟨k',u,hu⟩ := mrr.focus v t l
  obtain ⟨j,hj⟩ := haulYear q d k' k f
  -- This hauls e on the source.
  let g := labelHaul (u.seq j) h.symm
  -- Find corresponding wet isos.
  have lot : ∀ᶠ i in W.f, ∀ a,
      ∃ w : (cs.row i a).pay.map (mrr.radar.wet t i) ≅
        (due (yr x π i) (Z i) (mr π m i) (rs i) Ω (ℓs i)
          (b.retake (π.piece i))).map (d.row i).up,
        g.sees i (cs.lift i a) trivial = w.hom.src := by
    filter_upwards [mrr.large,wet,hu] with i s earns foc a

    obtain ⟨_,w,hw⟩ := displayed (earns a (mrr.lasts t i s)) _ (d.good i)
      (mrr.wet i s) (mrr.glance t i s)
    obtain ⟨_,up⟩ := foc s (cs.lift i a)
    refine ⟨w,?_⟩
    exact (u.sees_seq j i (cs.lift i a) trivial trivial).trans
      ((congrArg₂ (· ≫ ·) up (hj i)).trans hw.symm)
  exact ⟨_,cs.large.and lot,fun _ s => s.1,
    (paid.restrict (cs.large.and lot) (fun _ _ => trivial)).pull e
      (fun _ s => (s.2 s.1).choose)
      ⟨g.rod,g.eq⟩ (.of_forall fun _ s => (s.2 s.1).choose_spec)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
