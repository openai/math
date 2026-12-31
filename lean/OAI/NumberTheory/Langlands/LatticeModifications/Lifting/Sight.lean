module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Loom

/-!
# Recognition on arithmetic windows

Compatibility with a spectator is literal. Compatibility across rational
maps uses a graph term and a positive window over its denominator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Filter Topology ArithmeticIntersections Arith

variable {R : Arith}

/-- Uncurrying on the generic window. -/
def slide (A : R.C) (a : R.Bundle) :
    IsoA (R.toRat (A ⊗ₒ a.obj)) (R.toRat A ⊗ₒ a.inRat) :=
  (R.toRatT.mul _ _).symm.trans ((tLeft _).iso a.toRatIso)

theorem slide_nat {A B : R.C} (f : Mor A B) (a b : R.Bundle) (g : Mor a.obj b.obj) :
    R.toRat.map (f ⊗ₐ g) ≫ₐ (slide B b).hom =
      (slide A a).hom ≫ₐ (R.toRat.map f ⊗ₐ sendRat a b g) := by
  refine (R.toRatT.mul A a.obj).hom_epic.cancel.mp ?_
  have nat : (R.toRat.map f ⊗ₐ R.toRat.map g) ≫ₐ (R.toRatT.mul B b.obj).hom =
      (R.toRatT.mul A a.obj).hom ≫ₐ R.toRat.map (f ⊗ₐ g) := R.toRatT.mul_nat f g
  have e (A : R.C) (a : R.Bundle) : (R.toRatT.mul A a.obj).hom ≫ₐ (slide A a).hom =
      aid _ ⊗ₐ a.toRatIso.hom := (R.toRatT.mul A a.obj).hom_inv_seq _
  erw [← Mor.seq_assoc, ← nat, Mor.seq_assoc, e, ← Mor.seq_assoc (R.toRatT.mul A _).hom,
    e, ← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq, Bundle.toRatIso_natural]
  rfl

theorem slide_right (A : R.C) (a b : R.Bundle) (g : Mor a.obj b.obj) :
    R.toRat.map (aid _ ⊗ₐ g) ≫ₐ (slide A b).hom =
      (slide A a).hom ≫ₐ (aid _ ⊗ₐ sendRat a b g) := by
  rw [slide_nat,R.toRat.map_aid]

variable [Compatible R] {C : Ac.{0}} {S : ActionA C R.RatCat} {t : R.SlopeTilt}

namespace Loom

variable {F : AF C R.C} (l : Loom F S)
    {X Y Z : C} {n m : R.N}

local notation "Wire" X:max => t.cut (F X)
local notation "amp" X:max n:max => S X (beige n)

variable (t) in
structure Bench (u : Sb (Wire X)) (n : R.N) (v : Sb (Wire (amp X n))) : Prop where
  seen : v = l.see t n u

namespace Bench

variable {l} {u : Sb (t.cut (F X))} {u' : Sb (t.cut (F Y))}
    {v : Sb (t.cut (F (S X (beige n))))} (h : l.Bench t u n v)

def e (h : l.Bench t u n v) := (l.rail t n h.seen).choose

theorem hit :
    h.e.hom ≫ₐ l.arm (t.out u) (R.ofN n) = t.out v :=
  (l.rail t n h.seen).choose_spec

def glide (h : l.Bench t u n v) :
    IsoA (R.toRat (t.window v)) (R.toRat (t.window u) ⊗ₒ beige n) :=
  (R.toRat.iso h.e).trans (slide ..)

theorem glide_hom :
    h.glide.hom = R.toRat.map h.e.hom ≫ₐ (slide ..).hom := rfl

variable {v' : Sb (t.cut (F (S Y (beige n))))}

include h in
theorem sends (k : l.Bench t u' n v') (f : Mor X Y)
    (hf : (t.cut.map (F.map f)).Sends u u') :
    (t.cut.map (F.map (S.map f (aid _)))).Sends v v' := by
  rw [h.seen,k.seen,Mor.sends_iff_push,← l.see_push]
  have le := Mor.sends_iff_push.mp hf
  rw [← inf_eq_left, ← l.see_inf, inf_eq_left.mpr le]

theorem glide_nat (k : l.Bench t u' n v') (f : Mor X Y)
    (hf : (t.cut.map (F.map f)).Sends u u') :
    R.toRat.map (t.track (h.sends k f hf)) ≫ₐ k.glide.hom =
      h.glide.hom ≫ₐ (R.toRat.map (t.track hf) ⊗ₐ aid _) := by
  have a := l.arm_map (t.track_out hf) (R.ofN n) (R.ofN n) (aid _)
  rw [send_id] at a
  have b :
      t.track (h.sends k f hf) ≫ₐ k.e.hom =
        h.e.hom ≫ₐ (t.track hf ⊗ₐ aid _) := by
    apply t.cancel (t.high _) (l.arm_mono t n u')
    rw [Mor.seq_assoc,k.hit,t.track_out,Mor.seq_assoc,a, ← Mor.seq_assoc,h.hit]
  rw [glide_hom,glide_hom, ← Mor.seq_assoc, ← AF.map_seq, b, AF.map_seq,
    Mor.seq_assoc, slide_nat, send_id,Mor.seq_assoc]

end Bench
end Loom

variable {A B D : R.C}

/-- Graph pullback accepts any compatible map to the two windows from a high object. -/
private theorem graph_lift (g : Mor A B) (z : Sb (t.cut D))
    {u : Sb (t.cut A)} {v : Sb (t.cut B)}
    {f : Mor D A} {k : Mor D B}
    (i : f.IsIso) (e : f ≫ₐ g = k)
    (hu : (t.cut.map f).Sends z u) (hv : (t.cut.map k).Sends z v)
    (eq : z = (t.cut.map f).pull u ⊓ (t.cut.map k).pull v)
    {P} (hp : SlopeGE 0 P) (a : Mor P (t.window u)) (b : Mor P (t.window v))
    (h : a ≫ₐ t.out u ≫ₐ g = b ≫ₐ t.out v) :
    ∃ q, q ≫ₐ t.track hu = a ∧ q ≫ₐ t.track hv = b := by
  let r := a ≫ₐ t.out u ≫ₐ i.iso.inv
  have x : r ≫ₐ f = a ≫ₐ t.out u := by
    unfold r
    rw [Mor.seq_assoc,Mor.seq_assoc]
    erw [i.iso.inv_hom,Mor.seq_aid]
  have y : r ≫ₐ k = b ≫ₐ t.out v := by rw [← e,← Mor.seq_assoc,x,Mor.seq_assoc,h]
  have le : t.shadow r ≤ z := by
    rw [eq]
    apply le_inf
    · rw [← Mor.sends_iff_pull]
      exact (t.shadow_out u) ▸ Loom.shadow_square t x
    · rw [← Mor.sends_iff_pull]
      exact (t.shadow_out v) ▸ Loom.shadow_square t y

  obtain ⟨q,hq⟩ := (t.through hp z r).mp le
  refine ⟨q,t.ext_out hp ?_, t.ext_out hp ?_⟩
  · rw [Mor.seq_assoc,t.track_out,← Mor.seq_assoc,hq,x]
  · rw [Mor.seq_assoc,t.track_out,← Mor.seq_assoc,hq,y]

namespace Loom.Bench

variable {F : AF C R.C} {l : Loom F S} {X : C}
    {u : Sb (t.cut (F X))}
    {n m : R.N} {v : Sb (t.cut (F (S X (beige n))))}
    (h : l.Bench t u n v)

local notation "topOf" D:max => Sb.obj (R.trunc 0 D)
local notation "headOf" D:max => Sb.incl (R.trunc 0 D)

def tap (c : R.Bundle) (x : Mor c.obj (R.ofN n).obj) :
    Mor (topOf (t.window u ⊗ₒ c.obj)) (t.window v) :=
  headOf _ ≫ₐ (aid _ ⊗ₐ x) ≫ₐ h.e.inv

theorem tap_out (c : R.Bundle) (x : Mor c.obj (R.ofN n).obj) :
    h.tap c x ≫ₐ t.out v =
      headOf _ ≫ₐ (aid _ ⊗ₐ x) ≫ₐ l.arm (t.out u) (R.ofN n) := by
  rw [tap, Mor.seq_assoc, Mor.seq_assoc, ← h.hit, IsoA.inv_hom_seq]

theorem tap_glide (c : R.Bundle) (x : Mor c.obj (R.ofN n).obj) :
    R.toRat.map (h.tap c x) ≫ₐ h.glide.hom =
      R.toRat.map (headOf _) ≫ₐ (slide _ c).hom ≫ₐ (aid _ ⊗ₐ sendRat c (R.ofN n) x) := by
  rw [glide_hom, ← Mor.seq_assoc, ← AF.map_seq,tap,
    Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,
    AF.map_seq,Mor.seq_assoc,slide_right]

theorem tap_bill (c : R.Bundle) (x : Mor c.obj (R.ofN n).obj) (hx : (sendRat c (R.ofN n) x).IsIso) :
    len _ (R.toRat (t.window v)) - (len _).rk (R.toRat.map (h.tap c x)) =
      R.rk (R.trunc 0 (t.window u ⊗ₒ c.obj)).quot := by
  have i : ((slide _ c).hom ≫ₐ
      (aid (R.toRat (t.window u)) ⊗ₐ sendRat c (R.ofN n) x)).IsIso :=
    (slide _ c).hom_isIso.seq ((tLeft _).map_isIso hx)
  rw [← (len _).rk_seq_monic _ h.glide.hom_monic,h.tap_glide,
    (len _).rk_seq_monic _ i.monic, (len _).iso h.glide, ← (len _).isIso i,
    (len _).rk_monic (R.toRat_exact.map_monic (Sb.incl_monic _)),len_rat,len_rat,
    R.rk_exact (R.trunc _ _).short, add_sub_cancel_left]

variable {w : Sb (t.cut (F (S X (beige m))))}

theorem graph_test (j : l.Bench t u m w) (g : Mor (beige n) (beige m))
    (c : R.Bundle) {x : Mor c.obj (R.ofN n).obj} {y : Mor c.obj (R.ofN m).obj}
    (hx : (sendRat c (R.ofN n) x).IsIso)
    (hg : sendRat c (R.ofN n) x ≫ₐ g = sendRat c (R.ofN m) y)
    (z : Sb (t.cut D)) {f : Mor D (F (S X (beige n)))} {k : Mor D (F (S X (beige m)))}
    (i : f.IsIso) (e : f ≫ₐ F.map (S.map (aid _) g) = k)
    (hu : (t.cut.map f).Sends z v) (hv : (t.cut.map k).Sends z w)
    (eq : z = (t.cut.map f).pull v ⊓ (t.cut.map k).pull w) :
    ∃ (G : R.RatCat) (q : Mor G (R.toRat (t.window z))),
      len _ (R.toRat (t.window v)) - (len _).rk (q ≫ₐ R.toRat.map (t.track hu)) =
        R.rk (R.trunc 0 (t.window u ⊗ₒ c.obj)).quot ∧
      q ≫ₐ R.toRat.map (t.track hv) ≫ₐ j.glide.hom =
        q ≫ₐ R.toRat.map (t.track hu) ≫ₐ h.glide.hom ≫ₐ (aid _ ⊗ₐ g) := by
  have ok :
      h.tap c x ≫ₐ t.out v ≫ₐ F.map (S.map (aid _) g) =
        j.tap c y ≫ₐ t.out w := by
    rw [← Mor.seq_assoc,h.tap_out,j.tap_out,Mor.seq_assoc,Mor.seq_assoc,
      l.arm_den (t.out u) g c hg]
  obtain ⟨q,a,b⟩ := graph_lift _ z i e hu hv eq (R.trunc_ge _ _) _ _ ok
  refine ⟨_,R.toRat.map q,?_,?_⟩
  · rw [← AF.map_seq,a,h.tap_bill c x hx]
  · rw [← Mor.seq_assoc,← Mor.seq_assoc (R.toRat.map q), ← AF.map_seq,← AF.map_seq,b,a,
      ← Mor.seq_assoc (R.toRat.map _),h.tap_glide,j.tap_glide,Mor.seq_assoc,Mor.seq_assoc,
      ← tMap_seq,hg,Mor.aid_seq]

end Loom.Bench

variable {I : Type}
namespace Panel
variable {H : Ac.{0}} [Abel H] {F : I → AF C H} {p : Panel F}

local notation "P" => p.exact

theorem Closed.pullpair (h : p.Closed) {X Y : p.exact.cat} (g : Mor ((P).incl X) ((P).incl Y)) :
    ∃ Z, ∃ (f : Mor Z X) (k : Mor Z Y), ((P).incl.map f).IsIso ∧
      (P).incl.map f ≫ₐ g = (P).incl.map k ∧
      p.on ((P).incl Z) =
        (p.on ((P).incl X)).pull ((P).incl.map f) ⊓
        (p.on ((P).incl Y)).pull ((P).incl.map k) := by
  obtain ⟨Z,e,t⟩ := h.graph g
  have eq : p.on Z = (p.on ((P).incl X)).pull e.hom ⊓
      (p.on ((P).incl Y)).pull (e.hom ≫ₐ g) := by
    have a : (p.on _).pull (bip.lift e.hom (e.hom ≫ₐ g)) = p.on Z := Cut.ext t
    rw [← a,p.on_plus,Cut.plus_def,Cut.pull_inf,Cut.pull_pull,Cut.pull_pull,
      bip.lift_fst,bip.lift_snd]
  have ex : (P).allows e.hom :=
    (Cut.along_pull (u := p.on _) (v := p.on _)).mpr (eq.trans_le inf_le_left)
  have ey : (P).allows (e.hom ≫ₐ g) :=
    (Cut.along_pull (u := p.on _) (v := p.on _)).mpr (eq.trans_le inf_le_right)
  exact ⟨(P).of Z,(P).arrow ex,(P).arrow ey,e.hom_isIso,rfl,eq⟩

end Panel

namespace Panel

variable {F : I → AF C R.C} {p : Panel (view t F)}
    {w : Coin I} {U : UFrame I} {μ : C → ℝ}

local notation "P" => p.exact
local notation "amp" X:max n:max => p.exact.of (S (p.exact.incl X) (beige n))

/-- Rail identification gives the required sightedness, since rational
coefficients can be compared via positive windows of denominator bundles. -/
def sight (hp : p.Closed) (l : Looms F S)
    (spect : ∀ i X n, (l.spot i).Bench t (p.cut i X) n (p.cut i (S X (beige n))))
    (high : w.High U.f)
    (thick : ∀ X, w.Thick U.f (p.on X).ob (μ X)) :
    Sight S beige U p.obs w.r where
  v i X n := (spect i ((P).incl X) n).glide
  slot {X Y} f n := by
    have e : (P).allows (S.map ((P).incl.map f) (aid (beige n))) := fun i =>
      (spect i _ _).sends (spect i _ _) _ (p.sent f i)
    exact ⟨(P).arrow e,rfl,fun i => (spect i _ _).glide_nat (spect i _ _) _ (p.sent f i)⟩
  coeff X {n m} g := by
    obtain ⟨Z,f,k,j,e,tz⟩ := hp.pullpair (X := amp X n) (Y := amp X m) (S.map (aid _) g)
    obtain ⟨c,x,y,hx,hy⟩ := clear_denom g
    let A := (P).incl X
    have test i := (spect i A n).graph_test (spect i A m) g c hx hy _
      ((F i).map_isIso j) ((F i).map_seq _ _ |>.symm.trans (congrArg (F i).map e))
      (p.sent f i) (p.sent k i)
      (congrArg (fun u : Cut (view t F) _ => u i) tz)
    choose G q a b using test
    refine ⟨Z,f,k,G,q,e, ?_,b⟩
    refine ((thick A).tensor high c.obj).tail.congr' ?_
    exact .of_forall fun i => congrArg (w.r i * ·) (a i).symm

end Panel

namespace Looms

variable {F : I → AF C R.C} (l : Looms F S)

@[instance_reducible]
def tags (p : Tags C) (tensor : ∀ X : p.cat, ∀ a, p.tag (S (p.forget X) a)) :
    Looms (fun i => p.forget.seq (F i)) (p.action S tensor) where
  spot i := {
    move := fun X => (l.spot i).move (p.forget X)
    natural := fun f => (l.spot i).natural (p.forget.map f)
    unit := fun X => (l.spot i).unit (p.forget X)
    assoc := fun X => (l.spot i).assoc (p.forget X)
  }

@[instance_reducible]
def wide {p : WideA C} (h : Stable p S) :
    Looms (fun i => p.incl.seq (F i)) h.action where
  spot i := {
    move := fun X => (l.spot i).move (p.incl X)
    natural := fun f => (l.spot i).natural (p.incl.map f)
    unit := fun X => (l.spot i).unit (p.incl X)
    assoc := fun X => (l.spot i).assoc (p.incl X)
  }

end Looms

namespace Palette

variable {F : I → AF C R.C} (p : Palette (view t F))

/-- Conditions to extract a compatible law. -/
structure Flourishes (l : Looms F S) (μ : C → ℝ) (w : Coin I) (U : UFrame I) : Prop where
  high : w.High U.f
  inv : ∀ {X Y}, IsoA X Y → μ X = μ Y
  add : ∀ X Y, μ (bip X Y) = μ X + μ Y
  driven : p.Driven (l.spectator t w) U.f
  rows : ∀ {X} (u : Cut (view t F) X), p.Row u → w.Thick U.f u.ob (μ X)
  collar : p.Collar w U.f

namespace Flourishes

open Law Double

variable {p} {l : Looms F S} {μ : C → ℝ} {w : Coin I} {U : UFrame I}
    (h : p.Flourishes l μ w U)

local notation "Q" => p.panel.coarse (w.len t) U

/-- Seed finish at arithmetic windows. -/
theorem finish [AllLengths R.RatCat] [Serre.Available.{0}]
    [Calc] [EnvelopeAPI] [AmplificationAPI]
    (hs : S.Coherent) (hb : Batteries (beige (R := R))) (j : JoinPrinciple R.RatCat) :
    ∃ s : Stable (Q) (Driven.action h.driven),
      ∃ L, Law.Compatible s.action L ∧ ∀ X, L.mass ((Q).of X) = μ (p.wire X) := by
  have hd : p.Driven (l.spectator t w) U.f := h.driven
  have s := hd.network.scale hb (hd.coherent hs)
  let k : Looms (fun i => p.wire.seq (F i)) (Driven.action h.driven) := l.tags p.tags _
  have e : ∀ X, w.Thick U.f (p.viewed.on X).ob (μ (p.wire X)) :=
    fun X => p.thick_of_rows h.add h.rows _ (p.term X)
  refine ⟨s.coarse,finishSamples (p := p)
    (p.viewed.samples _ e (fun a => h.inv (p.wire.iso a)))
    (p.viewed.sight p.closed k ?_ h.high e) (p.vanish h.collar) s hb
    (fun n m => ⟨n ⊗ₒ m, ⟨.refl _⟩⟩) j⟩
  intro i X n
  exact ⟨congrArg (fun u : Cut _ _ => u i) ((hd.follows X).see n)⟩

end Flourishes
end Palette

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
