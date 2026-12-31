module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.AF.Untri

/-!
# Station shipments

Compare two pairing stations of the same shape, with the same wires.
We need no explicit compatibility of edge maps or battery insertions.
The category change displays prices; the coefficient change preserves
length. The seed and the realization, *with spectators*, and the
screen observations, match across the two views up to isomorphism.
These identifications respect the comparison isomorphisms.

`Pass`: from `Shipment.Good` to `Waybill` (black-box transfer
property). We prove here the consequences for sessions, etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {b b' c c' : Base S} {s t : Format}

structure Shipment (x : Station b s) (x' : Station b' s) (go : AF b.cat.ac b'.cat.ac) where
  eqw : x.wire = x'.wire
  u (a : S) : IsoA (go (b.w a)) (b'.w a)
  loc : AF x.coeff x'.coeff
  rel : AI (x.real.seq loc) x'.real
  read (i : s.Label) : AI ((x.screen.view i).seq loc) (go.seq (x'.screen.view i))

namespace Shipment

variable {x : Station b s} {x' : Station b' s} {go : AF b.cat.ac b'.cat.ac}
  (g : Shipment x x' go)

structure Good : Prop where
  scale : g.loc.Scales 1
  display : x.price.Display x'.price go.untri
  compare (i a) :
    g.loc.map (x.seed.run i a).hom ≫ₐ ((g.read i).app _).hom ≫ₐ
      (x'.screen.view i).map (g.u a).hom =
    (g.rel.app _).hom ≫ₐ
      x'.real.map ((IsoA.ofEq (congrFun g.eqw i)).hom ▷ₐ a) ≫ₐ
      (x'.seed.run i a).hom

end Shipment

/-- Wire equality cast on masks, directly via substitution to minimize bookkeeping. -/
abbrev wireCast {α : Sort*} {X Y : α} (P : α → Sort*) (h : X = Y) (v : P X) : P Y :=
  h ▸ v

variable {x : Station b s} {x' : Station b' s} {y : Station c t} {y' : Station c' t}

/-- A transfer with no change of wires or masks.

Pull voices back, preserving programs and scores and changing charges
by composition; push partial presentations forward.
-/
structure Waybill (x : Station b s) (x' : Station b' s)
    (f : b.cat → b'.cat) : Prop where
  eqw : x.wire = x'.wire
  partial' {a} (M : x.layout.Mask a) (u : Request b a) e :
    x.Partial M u e →
    ∃ u', x'.Partial (fun i => wireCast (fun w => Sb (w ⊗ₒ a)) (congrFun eqw i) (M i)) u' e
  back (q' : Voice x') :
    ∃ q : Voice x, q.charge = q'.charge ∘ f ∧
      wireCast Program (congrFun eqw s.box) q.run.p = q'.run.p ∧
      ∀ {a} (U : Sb (x.box ⊗ₒ a)), q.run.score U =
        q'.run.score (wireCast (fun w => Sb (w ⊗ₒ a)) (congrFun eqw s.box) U)

namespace Waybill

variable {f : b.cat → b'.cat} {g : c.cat → c'.cat}
  (h : Waybill x x' f) (k : Waybill y y' g)

lemma refl (x : Station b s) : Waybill x x id where
  eqw := rfl
  partial' _ u _ hu := ⟨u, hu⟩
  back q := ⟨q, rfl, rfl, fun _ => rfl⟩

def pull (h : Waybill x x' f) (q : Voice x') : Voice x := (h.back q).choose

lemma pull_charge (q : Voice x') : (h.pull q).charge = q.charge ∘ f :=
  (h.back q).choose_spec.1

lemma pull_p (q : Voice x') :
    wireCast Program (congrFun h.eqw s.box) (h.pull q).run.p = q.run.p :=
  (h.back q).choose_spec.2.1

lemma pull_score (q : Voice x') {a} (U : Sb (x.box ⊗ₒ a)) :
    (h.pull q).run.score U =
      q.run.score (wireCast (fun w => Sb (w ⊗ₒ a)) (congrFun h.eqw s.box) U) :=
  (h.back q).choose_spec.2.2 U

include h in
lemma powered {bank : Bank S} {χ : b'.cat → ℝ}
    (hp : Powered bank x' χ) : Powered bank x (χ ∘ f) := by
  cases x'
  cases h.eqw
  intro s hs
  obtain ⟨r, hr, hr'⟩ := hp s hs
  let q : Voice _ := ⟨χ, r, hr⟩
  exact ⟨_, h.pull_charge q ▸ (h.pull q).sound, fun i hi => (h.pull_score q _).trans_le (hr' i hi)⟩

include h in
lemma quotes {bank : Bank S} {χ : b'.cat → ℝ} {K : ℝ}
    (hp : Quotes bank x' χ K) : Quotes bank x (χ ∘ f) K := by
  obtain ⟨hp, _, _, ha, hb, e⟩ := hp
  exact ⟨hp, _, _, h.powered ha, h.powered hb, fun X => e _⟩

def pad (h : Waybill x x' f) (k : Waybill y y' g) (d : Pad x y) : Pad x' y' where
  reg := d.reg
  masks i j := wireCast Sb
    (congrArg₂ (fun X Y => X ⊗ₒ Y ⊗ₒ d.reg) (congrFun h.eqw i) (congrFun k.eqw j)) (d.masks i j)

/-- Give `x'` and `y'` the very same pairing masks, rates, etc. -/
def session (h : Waybill x x' f) (k : Waybill y y' g)
    (v : Session x y) : Session x' y' :=
  ⟨v.bank, fun n => h.pad k (v.pad n), v.err⟩

variable (v : Session x y)

lemma swap : (h.session k v).swap = k.session h v.swap := by
  cases x'; cases h.eqw
  cases y'; cases k.eqw
  rfl

lemma swap_pad (d : Pad x y) : (h.pad k d).swap = k.pad h d.swap := by
  cases x'; cases h.eqw
  cases y'; cases k.eqw
  rfl

lemma copies : (h.session k v).Copies ↔ v.Copies := by
  cases x'; cases h.eqw
  cases y'; cases k.eqw
  rfl

lemma credit {bank : Bank S} {d : Pad x y} {e} (p : d.Credit bank e) :
    (h.pad k d).Credit bank e := by
  cases x'; cases h.eqw
  cases y'; cases k.eqw
  exact p

lemma ok {bank : Bank S} {d : Pad x y} {e} (p : d.Ok bank e) :
    (h.pad k d).Ok bank e := by
  cases x'; cases h.eqw
  cases y'; cases k.eqw
  refine ⟨⟨p.nonneg, ?_, ?_⟩, p.credit, p.swap_credit⟩
  · intro j
    obtain ⟨u, hu⟩ := p.left j
    exact h.partial' _ u _ hu
  · intro i
    obtain ⟨u, hu⟩ := p.right i
    exact k.partial' _ u _ hu

lemma good (hv : v.Good) (hx : x'.Good) (hy : y'.Good) :
    (h.session k v).Good :=
  ⟨hx, hy, fun n => h.ok k (hv.ok n), hv.zero, (h.copies k _).mpr hv.copies, by
    rw [swap, copies]; exact hv.copies'⟩

lemma read (d : Pad x y) (p : Voice x') (q : Voice y') :
    d.read (h.pull p).run (k.pull q).run = (h.pad k d).read p.run q.run := by
  cases x'; cases h.eqw
  cases y'; cases k.eqw
  exact congrArg₂ (fun p q => Program.read p q (len S) d.box) (h.pull_p p) (k.pull_p q)

lemma tracks (d : Pad x y) (p : Voice x') {e} (hp : (h.pad k d).Tracks p.run e) :
    d.Tracks (h.pull p).run e := by
  cases x'; cases h.eqw
  cases y'; cases k.eqw
  exact fun j => (h.pull_score _ _).trans_le (hp j)

def chord (h : Waybill x x' f) (p : Chord x') : Chord x := ⟨h.pull p.plus, h.pull p.minus⟩

lemma bracket (d : Pad x y) (p : Chord x') (q : Chord y') (K L : ℝ) :
    d.bracket K L (h.chord p) (k.chord q) = (h.pad k d).bracket K L p q := by
  simp only [Pad.bracket, chord, h.read k]

lemma valid {χ : b'.cat → ℝ} {K} {p : Chord x'}
    (hp : p.Valid (h.session k v) χ K) : (h.chord p).Valid v (χ ∘ f) K :=
  ⟨fun n => h.tracks k _ _ (hp.plus n), fun n => h.tracks k _ _ (hp.minus n),
   hp.nonneg, fun X => by simp only [chord, pull_charge, Function.comp_apply, hp.price]⟩

lemma result {χ : b'.cat → ℝ} {ψ : c'.cat → ℝ} {r}
    (hr : (h.session k v).Result χ ψ r) : v.Result (χ ∘ f) (ψ ∘ g) r := by
  obtain ⟨K, L, p, q, hp, hq, e⟩ := hr
  rw [swap] at hq
  refine ⟨K, L, _, _, h.valid k v hp, k.valid h _ hq, ?_⟩
  simp only [bracket]
  exact e

end Waybill
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
