module
public import OAI.NumberTheory.RankCircuits.Flags.Iso

/-!
# Dropping precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096

variable {h g : Scale} {A : Arena h} {B : Arena g} {V : A.Obj} {W : B.Obj}
variable {x y : V.Pt} {a : h.R} {b : g.R}

/-- Correspondence of residue values, fine to coarse. -/
@[trop_unfold] def Tracks (a : h.R) (b : g.R) := g.Tiny (a.val - b.val)

theorem Tracks.eq (t : Tracks a b) : g.res a.val = b := by rtrop
theorem Tracks.mod (t : Tracks a b) : g.Mod a.val := by rtrop

theorem tracks (m : g.Mod a.val) : Tracks a (g.res a.val) := by rtrop

namespace Pt

def Fits (x : V.Pt) (g : Scale) := ∃ a, g.Mod a.val ∧ x.box a

theorem box.fits (p : x.box a) (m : g.Mod a.val) : x.Fits g := ⟨a,m,p⟩

theorem Fits.up {g' : Scale} (p : x.Fits g) (l : g ≤ g') : x.Fits g' :=
  let ⟨_,m,q⟩ := p; ⟨_,by trop,q⟩

theorem Fits.bound (p : x.Fits g) : ∃ a, 0 ≤ a ∧ g.Mod a.val ∧ x.box a :=
  let ⟨_,m,q⟩ := p; ⟨_,le_max_left .., by rtrop, q.mono (le_max_right ..)⟩

theorem fits_const (V : A.Obj) (m : g.Mod a.val) : (V.const a).Fits g :=
  ⟨|a|, by rtrop, by flat (0 : V.Pt); cash⟩

@[simp] theorem fits_zero : (0 : V.Pt).Fits g := fits_const _ (by rtrop)

theorem fits_clip (x : V.Pt) (m : g.Mod a.val) : (x.clip a).Fits g :=
  ⟨|a|,by rtrop,by flat x; cash⟩

@[simp] theorem fits_same (x : V.Pt) : x.Fits h :=
  let ⟨_,_,p⟩ := x.exists_box; ⟨_,by rtrop,p⟩

namespace Fits

theorem both (p : x.Fits g) (q : y.Fits g) :
    ∃ a, 0 ≤ a ∧ g.Mod a.val ∧ x.box a ∧ y.box a :=
  let ⟨_,n,m,r⟩ := p.bound; let ⟨_,k,s⟩ := q
  ⟨_,n.trans (le_max_left ..),by rtrop,r.mono (le_max_left ..),s.mono (le_max_right ..)⟩

theorem add (p : x.Fits g) (q : y.Fits g) : (x + y).Fits g :=
  let ⟨_,m,r⟩ := p; let ⟨_,k,s⟩ := q; ⟨_,by rtrop,r.add s⟩

theorem smul (p : x.Fits g) (m : g.Mod a.val) : (a • x).Fits g :=
  let ⟨_,k,r⟩ := p; ⟨_,by rtrop,r.smul a⟩

theorem shift (p : x.Fits g) (m : g.Mod a.val) : (x.shift a).Fits g := p.add (fits_const _ m)

theorem seg (p : x.Fits g) (q : y.Fits g) (t) : (x.seg y t).Fits g :=
  let ⟨_,_,m,r,s⟩ := p.both q; ⟨_,m,r.seg s _⟩

theorem sup (p : x.Fits g) (q : y.Fits g) : (x ⊔ y).Fits g :=
  let ⟨_,_,m,r,s⟩ := p.both q; ⟨_,m,r.1.trans le_sup_left,sup_le r.2 s.2⟩

theorem inf (p : x.Fits g) (q : y.Fits g) : (x ⊓ y).Fits g :=
  let ⟨_,_,m,r,s⟩ := p.both q; ⟨_,m,le_inf r.1 s.1,inf_le_left.trans r.2⟩

end Fits
end Pt
namespace Obj

/-- Drop of precision, e.g. high precision point to its low precision image. -/
structure Drop (V : A.Obj) (W : B.Obj) where
  /-- May be junk off Fits! -/
  map : V.Pt → W.Pt
  legal : Legal (fun (x : V.Pt) (_ : x.Fits g) => map x)
  le : g ≤ h
  pair {x y : V.Pt} : x.Fits g → y.Fits g → Tracks (x.pair y) ((map x).pair (map y))
  const {a : h.R} {b : g.R} : Tracks a b → map (V.const a) = W.const b
  add {x y : V.Pt} : x.Fits g → y.Fits g → map (x+y) = map x + map y
  sup {x y : V.Pt} : x.Fits g → y.Fits g → map (x ⊔ y) = map x ⊔ map y
  inf {x y : V.Pt} : x.Fits g → y.Fits g → map (x ⊓ y) = map x ⊓ map y
  smul {x : V.Pt} {a : h.R} {b : g.R} : x.Fits g → Tracks a b → map (a • x) = b • map x

namespace Drop
variable (D : V.Drop W)

instance : CoeFun (V.Drop W) (fun _ => V.Pt → W.Pt) := ⟨map⟩

def map' (x : V.Pt) (_ : x.Fits g) := D x

instance : Law (V.Drop W) (A.ptSpace.hom ((trivialSpace Unit).hom B.ptSpace)) :=
  Law.pull map'

instance : AllLegal (V.Drop W) := ⟨fun d => d.legal⟩

@[legal] theorem legal_map' : Legal (@map' _ _ A B) := by
  legal_intro I v lv w lw d ld; exact ld

@[simp] theorem zero : D 0 = 0 := D.const (by rtrop)

theorem shift (p : x.Fits g) (t : Tracks a b) : D (x.shift a) = (D x).shift b := by
  rw [Pt.shift,D.add p (Pt.fits_const _ t.mod),D.const t]; rfl

theorem clip (p : x.Fits g) (t : Tracks a b) : D (x.clip a) = (D x).clip b := by
  have k : Tracks (-a) (-b) := by rtrop
  rw [Pt.clip,D.inf (p.sup (Pt.fits_const _ k.mod)) (Pt.fits_const _ t.mod),
    D.sup p (Pt.fits_const _ k.mod),D.const k,D.const t]; rfl

theorem seg (p : x.Fits g) (q : y.Fits g) (t : Tracks a b) :
    D (x.seg y a) = (D x).seg (D y) b := by
  have k : Tracks (min (max a 0) 1) (min (max b 0) 1) := by rtrop
  have r : Tracks (1-min (max a 0) 1) (1-min (max b 0) 1) := by rtrop
  rw [Pt.seg,D.add (p.smul r.mod) (q.smul k.mod),D.smul p r,D.smul q k]; rfl

theorem tr (p : x.Fits g) : Tracks x.tr (D x).tr := by
  have k : Tracks (1:h.R) (1:g.R) := by rtrop
  rw [Pt.tr,Pt.tr, ← D.const k]
  exact D.pair p (Pt.fits_const _ k.mod)

include D in
theorem mass : Tracks V.mass W.mass := by
  have k : Tracks (1:h.R) (1:g.R) := by rtrop
  simpa [D.const k] using D.tr (Pt.fits_const _ k.mod)

theorem d (p : x.Fits g) (q : y.Fits g) : Tracks (x.d y) ((D x).d (D y)) := by
  unfold Pt.d
  have s (z : h.R) (w : g.R) (t : Tracks z w) : Tracks z.sqrt w.sqrt := by
    rw [← t.eq, ← Scale.res_sqrt t.mod,Tracks,Scale.R.val_sqrt]; rtrop
  apply s; rtrop [D.pair p p,D.pair q q,D.pair p q]

theorem norm (p : x.Fits g) : Tracks x.norm (D x).norm := by
  rw [Pt.norm,Pt.norm, ← D.zero]
  exact D.d p Pt.fits_zero

theorem owe (p : x.Fits g) (q : y.Fits g) (t : Tracks a b) :
    Tracks (x.owe y a) ((D x).owe (D y) b) := by
  rw [Pt.owe,Pt.owe, ← D.shift p t, ← D.sup (p.shift t.mod) q]
  rtrop [D.tr ((p.shift t.mod).sup q),D.tr q]

theorem tail (p : x.Fits g) (q : y.Fits g) (t : Tracks a b) :
    Tracks (x.tail y a) ((D x).tail (D y) b) := by
  rw [Pt.tail,Pt.tail, ← D.shift p t, ← D.sup (p.shift t.mod) q]
  exact D.d ((p.shift t.mod).sup q) q

theorem owe_zero (p : x.Fits g) (q : y.Fits g) :
    Tracks (x.owe y 0) ((D x).owe (D y) 0) := D.owe p q (by rtrop)

theorem d₁ (p : x.Fits g) (q : y.Fits g) : Tracks (x.d₁ y) ((D x).d₁ (D y)) := by
  unfold Pt.d₁; rtrop [D.owe_zero p q,D.owe_zero q p]

theorem le_iff (p : x.Fits g) (q : y.Fits g) :
    D x ≤ D y ↔ g.Tiny (x.owe y 0).val := by
  rw [← show (D x).owe (D y) 0 = 0 ↔ D x ≤ D y by simp]
  rtrop [D.owe_zero p q]

theorem eq_iff (p : x.Fits g) (q : y.Fits g) : D x = D y ↔ g.Tiny (x.d y).val := by
  rw [← Pt.d_eq_zero]; rtrop [D.d p q]

theorem mono (p : x.Fits g) (q : y.Fits g) (l : x ≤ y) : D x ≤ D y := by
  rw [← sup_eq_right, ← D.sup p q, sup_eq_right.mpr l]

theorem box (t : Tracks a b) (k : x.box a) : (D x).box b := by
  have r : Tracks (-a) (-b) := by rtrop
  rw [Pt.box, ← D.const r, ← D.const t]
  exact ⟨D.mono (Pt.fits_const _ r.mod) (k.fits t.mod) k.1,
    D.mono (k.fits t.mod) (Pt.fits_const _ t.mod) k.2⟩

end Drop
end Obj
end OAI.NumberTheory.RankCircuits.Arena
