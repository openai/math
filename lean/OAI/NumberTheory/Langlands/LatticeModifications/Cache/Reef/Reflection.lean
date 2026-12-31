module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Steering.Steer
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Fenestration
public import OAI.NumberTheory.Langlands.LatticeModifications.LampSquare
public import OAI.NumberTheory.Langlands.BUP.Inlet

/-!
# Packed reflection

A calibrated version of the fenestration splice. From sparse draws on
rows build a frame on the through-pile roll, with isos agreeing with those
draws through the chosen inlet. The agreement refers to the actual clasp
on each tick reading, so can be used for further comparisons, such as of
maps from these objects to joint revenue objects.

All frame naturality is by detecting commutation on rows; we need the
inlet for edges and the fleet for tickwise functors *and* tick maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG _root_.Filter Probe BUP

set_option autoImplicit false


private lemma square {A : Type} [SmallCategory A]
    {x y z w : A} {a a' : x ⟶ y} {b b' : y ⟶ w} {c c' : x ⟶ z} {d d' : z ⟶ w}
    (i : a = a') (j : b = b') (k : c = c') (l : d = d')
    (e : a' ≫ b' = c' ≫ d') : a ≫ b = c ≫ d := by
  rw [i,j,k,l,e]

namespace Reflection

-- Helper to paste the row evaluations' frame isos and the row window isos.
section
variable {A : Type} [SmallCategory A]
private lemma paste {x y x' y' u v : A}
    {a : x ⟶ y} {b : x' ⟶ y'} {c : u ⟶ v}
    {p : x ≅ x'} {q : y ≅ y'} {r : x' ≅ u} {s : y' ≅ v}
    (h : a ≫ q.hom = p.hom ≫ b)
    (k : b ≫ s.hom = r.hom ≫ c) :
    a ≫ (q ≪≫ s).hom = (p ≪≫ r).hom ≫ c := by
  rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,h,Category.assoc,k,Category.assoc]
end

variable [Serre.Available.{0}] {L : Type} {W : UFrame L}
  {σ : Type} {d : σ → ℕ}
  {A : Heart} {H : L → Heart}
  {E : AF A.C (Heart.step W H).C}
  {G : Graph} {S : L → Graph} {h : ∀ i, G.Dap (S i)}
  {R : Roll G (Line ℚ d) A.C}
  {r : ∀ i, Roll (S i) (Line ℚ d) (H i).C}
  {V : ∀ i, Roll G (Line ℚ d) (H i).C}
  (w : Fenestration W E h R r V)
  {s : Scale W H}

variable {C : L → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP W C}
  {X : G.Rep K.cat.Obj}
  {x : ∀ i, (S i).Rep (C i).Obj}
  (m : K.Inlet h x X)
  {J : Light K.cat (Mint.pileMetal W s.row) d}
  {j : ∀ i, Light (C i) (s.row i).metal d}
  (f : K.Fleet s.tank (fun i => (j i).rep) J.rep)
  {p : L → Prop}
  (frames : ∀ i, p i → Light.Frame (j i) ((r i).post (s.row i).up) (x i))

abbrev canvas (v : G.Obj) (t : Line ℚ d) :=
  (f.ferry (Steering.post t)).sail (m.moor v)
variable (s) in
abbrev film (v t) (k : R.live v t) :=
  s.moor (w.coils.clasp ⟨v,t,k⟩)

variable (s) in
abbrev paint i := (w.window i).post (s.row i).up

abbrev pane (v t i) (hp : p i) (l : (V i).live v t) (a : (h i).ok v) :=
  (frames i hp).iso _ _ ((paint w s i).live a l) ≪≫ (paint w s i).iso v a t

def Reads (v t) (k : R.live v t)
    (a : (Light.trace J t).obj (X.obj v) ≅ (s.flat E).up.obj (R.obj v t)) : Prop :=
  ∃ u : (canvas m f v t).Haul (film w s v t k) a.hom,
    ∀ i hp l b, u.sees i b trivial = (pane w frames v t i hp l b).hom

variable (wide : ∀ᶠ i in W.f, p i) (good : s.tank.Afloat)
include good wide

lemma reads (v t) (k : R.live v t) :
    ∃ a, Reads w m f frames v t k a := by
  obtain ⟨a,u,hu⟩ := (canvas m f v t).iso (film w s v t k) good
    (wide.and (w.lit v t k)) (fun i e b _ => pane w frames v t i e.1 e.2 b)
  exact ⟨a,u,fun i hp l b => hu i ⟨hp,l⟩ b trivial⟩

private lemma horizontal (v) {t t'} (e : t ⟶ t') (k : R.live v t) (l : R.live v t')
    {a b} (ha : Reads w m f frames v t k a) (hb : Reads w m f frames v t' l b) :
    (Steering.swing J.rep e).app (X.obj v) ≫ b.hom =
      a.hom ≫ (s.flat E).up.map (R.map v e) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨z,hz⟩ := hb
  let edge : (StripQuiver G R.live).edge ⟨v,t,k⟩ ⟨v,t',l⟩ := .map e
  obtain ⟨r₀,hr⟩ := s.haul _ _ (R.map v e) (fun i => (V i).map v e) (w.coils.rel edge)
  obtain ⟨g⟩ := Steering.turn f e
  apply (g.cargo (m.moor v)).detect_sq z u r₀ good
  filter_upwards [wide,w.lit v t k,w.lit v t' l] with i hi lt lt' hv _ _ _
  refine square (g.sees_cargo (m.moor v) i hv) (hz i hi lt' hv) (hu i hi lt hv) (hr i) ?_
  exact paste (p := (frames i hi).iso _ _ ((paint w s i).live hv lt))
    (((frames i hi).vertex _).naturality e _ _)
    ((paint w s i).map _ hv e)

private lemma vertical {v v'} (e : G.edge v v') (t) (k : R.live v t) (l : R.live v' t)
    {a b} (ha : Reads w m f frames v t k a) (hb : Reads w m f frames v' t l b) :
    (Light.trace J t).map (X.map e) ≫ b.hom =
      a.hom ≫ (s.flat E).up.map (R.stroke e t) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨z,hz⟩ := hb
  let edge : (StripQuiver G R.live).edge ⟨v,t,k⟩ ⟨v',t,l⟩ := .stroke e
  obtain ⟨r₀,hr⟩ := s.haul _ _ (R.stroke e t) (fun i => (V i).stroke e t) (w.coils.rel edge)
  let ferry := f.ferry (Steering.post t)
  apply (ferry.carry (m.haul e)).detect_sq z u r₀ good
  filter_upwards [wide,w.lit v t k,w.lit v' t l,m.total.has e] with i hi lt lt' he hv hv' _ _
  refine square ((ferry.sees_carry (m.haul e) i hv hv').trans
      (congrArg (Light.trace (j i) t).map (m.sees e i he hv hv')))
    (hz i hi lt' hv') (hu i hi lt hv) (hr i) ?_
  exact paste (p := (frames i hi).iso _ _ ((paint w s i).live hv lt))
    ((frames i hi).naturality ((h i).map e he hv hv') _ _ _)
    ((paint w s i).stroke e he hv hv' t)

theorem reflect :
    ∃ g : Light.Frame J (R.post (s.flat E).up) X,
      ∀ v t k, Reads w m f frames v t k (g.iso v t k) := by
  choose a ha using reads w m f frames wide good
  refine ⟨⟨fun v => ⟨a v,?_⟩, ?_⟩,ha⟩
  · exact fun e k l => horizontal w m f frames wide good v e k l (ha ..) (ha ..)
  · exact fun e t k l => vertical w m f frames wide good e t k l (ha ..) (ha ..)

end Reflection
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
