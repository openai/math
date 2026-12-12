module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDiagram
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFil
public import OAI.NumberTheory.Transcendence.Geo.Topos.Subcomplex

/-! # Hodge filtration as subcomplexes

Filtered global smooth forms (`cxFil`), filtration membership at a
stalk (`IsStalkFil`), subcomplex of the sheaf (`shFil`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

section Cx
variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {U : Opens X} {V : Opens Y}
  {p q i : ℤ}

variable (X) in
def cxFil (p : ℤ) (U : Opens X := ⊤) : (cx X U).Subcomplex where
  obj _ := (fil p).toAddSubgroup.comap val.toAddMonoidHom
  d_mem _ _ h := IsFil.d h

theorem mem_cxFil {a : (cx X U).E i} :
    a ∈ cxFil X p U i ↔ IsFil (val a) p := Iff.rfl

instance : (cxFil X p U).Stable ℂ :=
  ⟨fun c _ h => by rw [mem_cxFil, map_smul]; exact IsFil.smul h c⟩

theorem cxFil_mono (h : q ≤ p) : cxFil X p U ≤ cxFil X q U :=
  fun _ _ ha => IsFil.mono ha h

theorem cxFil_nonpos (h : p ≤ 0) : cxFil X p U = ⊤ :=
  top_unique fun _ _ _ => isFil_nonpos h _

theorem cxFil_isGE : (cxFil X p U).cx.IsGE p := by
  intro j hj
  apply _root_.subsingleton_of_forall_eq 0
  rintro ⟨a,h⟩
  exact Subtype.ext (val_injective ((IsFil.eq_zero h a.property hj).trans (map_zero _).symm))

theorem mapsTo_cxFil {f : X → Y} (hf : HolOn f U) (m : MapsTo f U V) :
    (pullCx f hf.smoothOn m).MapsTo (cxFil Y p V) (cxFil X p U) :=
  fun _ _ h => IsFil.pull h hf m

end Cx

variable {X : Type} [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]
  {U : Opens X} {x : X} {y : Y} {p q i : ℤ}

def IsStalkFil (a : stalk x) (p : ℤ) : Prop :=
  ∃ (V : Opens X) (hx : x ∈ V) (α : Form X V), α.IsFil p ∧ germ hx α = a

theorem IsFil.germ {α : Form X U} (h : α.IsFil p) (hx : x ∈ U) :
    IsStalkFil (germ hx α) p :=
  ⟨U,hx,α,h,rfl⟩

theorem isStalkFil_of_germ {α : Form X U} (hx : x ∈ U) :
    IsStalkFil (germ hx α) p ↔
    ∃ (V : Opens X) (_ : x ∈ V) (le : V ≤ U), (restr le α).IsFil p := by
  constructor
  · rintro ⟨W,hx',β,h,e⟩
    obtain ⟨V,v,l,r,e⟩ := (germ_eq_restr ..).mp e
    exact ⟨V,v,r,e ▸ h.restr l⟩
  · rintro ⟨V,v,l,h⟩
    rw [← germ_restr l v]
    exact h.germ v

theorem isFil_iff_germ {α : Form X U} :
    α.IsFil p ↔ ∀ x (hx : x ∈ U), IsStalkFil (germ hx α) p :=
  ⟨fun h _ => h.germ, fun h => isFil_of_local fun x hx =>
    let ⟨V,v,β,g,e⟩ := h x hx
    ⟨V,β,v,eqAt_of_germ_eq e.symm,g⟩⟩

variable {a b : stalk x}

theorem IsStalkFil.mono (ha : IsStalkFil a p) (h : q ≤ p) : IsStalkFil a q := by
  obtain ⟨_,hx,_,hα,rfl⟩ := ha
  exact (hα.mono h).germ hx

theorem isStalkFil_nonpos (h : p ≤ 0) (a : stalk x) : IsStalkFil a p := by
  obtain ⟨_,hx,α,rfl⟩ := germ_surj a
  exact (isFil_nonpos h α).germ hx

theorem isStalkFil_zero (p : ℤ) : IsStalkFil (0 : stalk x) p :=
  ⟨⊤,trivial,0,isFil_zero p,map_zero _⟩

theorem IsStalkFil.both (ha : IsStalkFil a p) (hb : IsStalkFil b q) :
    ∃ (V : Opens X) (hx : x ∈ V) (α β : Form X V),
      α.IsFil p ∧ β.IsFil q ∧ germ hx α = a ∧ germ hx β = b := by
  obtain ⟨U,hx,α,hα,rfl⟩ := ha
  obtain ⟨V,kx,β,hβ,rfl⟩ := hb
  exact ⟨U ⊓ V,⟨hx,kx⟩,_,_,hα.restr inf_le_left,hβ.restr inf_le_right,
    germ_restr ..,germ_restr ..⟩

theorem IsStalkFil.add (ha : IsStalkFil a p) (hb : IsStalkFil b p) :
    IsStalkFil (a + b) p := by
  obtain ⟨_,hx,_,_,hα,hβ,rfl,rfl⟩ := ha.both hb
  rw [← map_add]
  exact (hα.add hβ).germ hx

theorem IsStalkFil.neg (ha : IsStalkFil a p) : IsStalkFil (-a) p := by
  obtain ⟨_,hx,_,hα,rfl⟩ := ha
  rw [← map_neg]
  exact hα.neg.germ hx

theorem IsStalkFil.smul (ha : IsStalkFil a p) (c : ℂ) : IsStalkFil (c • a) p := by
  obtain ⟨_,hx,_,hα,rfl⟩ := ha
  rw [← map_smul]
  exact (hα.smul c).germ hx

theorem IsStalkFil.mul (ha : IsStalkFil a p) (hb : IsStalkFil b q) :
    IsStalkFil (a * b) (p+q) := by
  obtain ⟨_,hx,_,_,hα,hβ,rfl,rfl⟩ := ha.both hb
  rw [← map_mul]
  exact (hα.mul hβ).germ hx

theorem IsStalkFil.mul_left (hb : IsStalkFil b p) (a : stalk x) : IsStalkFil (a * b) p :=
  zero_add p ▸ (isStalkFil_nonpos le_rfl a).mul hb

theorem IsStalkFil.mul_right (ha : IsStalkFil a p) (b : stalk x) : IsStalkFil (a * b) p :=
  add_zero p ▸ ha.mul (isStalkFil_nonpos le_rfl b)

theorem IsStalkFil.d (ha : IsStalkFil a p) : IsStalkFil ((stalk x).d a) p := by
  obtain ⟨_,hx,_,hα,rfl⟩ := ha
  rw [← germ_d]
  exact hα.d.germ hx

theorem IsStalkFil.stalkPull {c : stalk y} (hc : IsStalkFil c p)
    {f : X → Y} (hf : HolAt f x) (e : f x = y) :
    IsStalkFil ((stalkPull f hf.smoothAt e).f c) p := by
  subst y
  obtain ⟨V,hy,β,hβ,rfl⟩ := hc
  obtain ⟨W,hx,h⟩ := TopSite.exists_open_forall
    (hf.eventually.and (hf.continuousAt.tendsto.eventually (TopSite.eventually_mem hy)))
  have g : HolOn f W := fun x k => (h x k).1
  rw [stalkPull_germ hx hy g.smoothOn (fun x k => (h x k).2)]
  exact (hβ.pull g _).germ hx

theorem IsStalkFil.exists_hasDeg (ha : IsStalkFil a p) (hd : a ∈ (stalk x).deg i) :
    ∃ (V : Opens X) (hx : x ∈ V) (α : Form X V),
      α.HasDeg i ∧ α.IsFil p ∧ germ hx α = a := by
  obtain ⟨U,hx,α,hα,rfl⟩ := ha
  obtain ⟨V,hv,le,h⟩ := (germ_mem_deg hx).mp hd
  exact ⟨V,hv,_,h,hα.restr le,germ_restr ..⟩

theorem IsStalkFil.eq_zero (ha : IsStalkFil a p) (hd : a ∈ (stalk x).deg i)
    (hi : i < p) : a = 0 := by
  obtain ⟨_,_,_,hd',h,rfl⟩ := ha.exists_hasDeg hd
  rw [h.eq_zero hd' hi,map_zero]

theorem open_isStalkFil : (sh X).sheets.Open (fun _ a => IsStalkFil a p) := by
  intro U s hs x hx h
  obtain ⟨α,e⟩ := good_iff.mp hs
  rw [← e,isStalkFil_of_germ] at h
  obtain ⟨V,v,l,h⟩ := h
  refine ⟨V,⟨v⟩,l.hom,rfl,fun _ hy => ?_⟩
  rw [← e, ← germ_restr l hy.down]
  exact h.germ _

variable (X) in
def shFil (p : ℤ) : (sh X).cx.Subcomplex where
  stalk _ :=
    { obj := fun _ =>
        { carrier := {a | IsStalkFil a.val p}
          zero_mem' := isStalkFil_zero p
          add_mem' := IsStalkFil.add
          neg_mem' := IsStalkFil.neg }
      d_mem := fun _ _ => IsStalkFil.d }
  isOpen i := open_isStalkFil.preimage ((sh X).map_piece_val i)

theorem mem_shFil {a : ((sh X).cx.stalk x).E i} :
    a ∈ shFil X p x i ↔ IsStalkFil a.val p := Iff.rfl

instance : (shFil X p).Stable ℂ :=
  ⟨fun _ => ⟨fun c _ h => IsStalkFil.smul h c⟩⟩

theorem shFil_mono (h : q ≤ p) : shFil X p ≤ shFil X q :=
  fun _ _ _ ha => IsStalkFil.mono ha h

theorem shFil_isGE : (shFil X p).cx.IsGE p := by
  intro x j hj
  apply _root_.subsingleton_of_forall_eq 0
  rintro ⟨a,h⟩
  exact Subtype.ext (GA.Piece.ext (IsStalkFil.eq_zero h a.property hj))

theorem mapsTo_shFil (f : C(X, Y)) (hf : ∀ x, HolAt f x) :
    (shMap f (fun x => (hf x).smoothAt)).cx.MapsTo (shFil Y p) (shFil X p) :=
  fun x _ _ h => IsStalkFil.stalkPull h (hf x) rfl

theorem germHom_mapsTo (hx : x ∈ U) :
    (germHom hx).cx.MapsTo (cxFil X p U) (shFil X p x) :=
  fun _ _ h => IsFil.germ h hx

end Form
end OAI.NumberTheory.Transcendence.Analytic
