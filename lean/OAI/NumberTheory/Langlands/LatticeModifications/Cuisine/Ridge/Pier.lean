module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Line
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Scout
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Paste
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Latch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Screen

/-!
# Matching at a pier: low comparison via one joint ridge
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

section
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J Z : Type}
variable {x : Lot K I} {y : Lot K J}
variable {B : Bight x y}
variable {lo hi lo' hi' : Qty → Prop} {p : Permit x.M} {p' : Permit y.M}
variable {k : Recipe x.U x.v.lamp Z} {k' : Recipe y.U y.v.lamp Z}
variable {n : ℕ} {φ : Flight x.M n} {ψ : Flight y.M n} {w : Qty}
variable {t : Buoy I K} {c c' : ℝ}

lemma pier (G : Bridge B) (X : Geo x) (ne : x.hedge.st.F.Nonempty)
    (r : Rule x.hedge.st x.v lo hi p k) (r' : Rule y.hedge.st y.v lo' hi' p' k')
    (pass : B.Pass hi k k')
    (ht : t.Valid x) (s : Afloat x t c) (s' : Afloat y (t.reindex B.g) c')
    (l : lo t.fare) (l' : lo' t.fare)
    (h : hi (t.fare + w)) (h' : hi' (t.fare + w))
    (pair : B.Copies φ ψ)
    (v : φ.Valid x.hedge.st w) (v' : ψ.Valid y.hedge.st w) (a : p w φ) (a' : p' w ψ) :
    ∃ b b' i, B.spots b b' i ∧
      Ship x t.fare b (fun i => (t.bag i).width) t.mark c ∧
      Ship y t.fare b' (fun j => (t.bag (B.g j)).width) (t.mark ∘ B.g) c' ∧
      (∃ f : Tape x.M (t.batch x) b, Withdraws x.U f) ∧
      (∃ f : Tape y.M ((t.reindex B.g).batch y) b', Withdraws y.U f) ∧
      ∀ z, Paints B.L B.R i (k.k t.fare b z) (k'.k t.fare b' z) := by
  have fit := fits_old ne pair.early ht
  have fit' := fits_right G ne pair v ht
  obtain ⟨i, hi, edge⟩ := pair.couple t ht (fun u => X.holds (swell v s fit u))
  refine ⟨(t.batch x).mul (φ.load ⊥), ((t.reindex B.g).batch y).mul (ψ.load ⊥), i ⊥,
    hi ⊥, swell_bottom v s fit, swell_bottom v' s' fit', to_bottom v _, to_bottom v' _, ?_⟩
  intro z
  rw [r l s v a h fit, r' l' s' v' a' h' fit']
  exact paints_screen G.left.exact G.right.exact (fun e => edge _ _ e.2)
    (fun e => pass h (swell_exit v s fit e) (hi _) z)

end

open Stereo
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I Z : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
variable {F : Face} {t : Twin}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
variable {n : T.Records} {q : y.Buttons} {u : Twin}


lemma haul {B : Bight (x.harbor U t.face m) (y.harbor V u.face n)}
    (hx : Ready U p s t m) (hy : Ready V q s u n) (sub : t.face ⊆ u.face)
    (G : Bridge B) (mir : Mirror B (yearPolicy p m) (yearPolicy q n)) :
    Hauls t u B := by
  intro Z _ σ τ σ' τ' r r' st _ lo hi k k' pass b valid l c sw
  let X := hx.xy.geo
  let Y := hy.xy.geo
  obtain ⟨w, hw⟩ := st.hi.exists_wide
  have plus : τ.Wide (b.fare + w) := by
    rw [add_comm]; exact hw.add l.1.supports l.1.nonneg
  have rays := mir.paired_dry hx.xy hy.xy le_rfl sub (ray_white hx.xy hw.1)
  obtain ⟨φ,ψ,v,v',pair,_⟩ := rays.left ManyRoles.univ sw.marked.regular.spare
  obtain ⟨a,a',i,spot,s,_,⟨f,g,hfg,hgf⟩,_,cash⟩ :=
    pier G X hx.xy.age.choose_spec.nonempty k k' pass valid sw (G.float X Y sw)
      l (lo _ l) plus (hi _ plus) pair v.2.1 v'.2.1 v v'
  exact ⟨a,a',i,s,⟨f,g,⟨_,_, meal_cancel (X.holds s) hfg,
    meal_cancel (X.holds sw) hgf⟩,rfl,rfl⟩,spot,cash⟩

lemma dry_bid [GeneralizedBooleanAlgebra Z]
    {B : Bight (x.harbor U F m) (y.harbor V F n)}
    {wide : Qty → Prop} {r : Recipe U (x.lamp m) Z} {r' : Recipe V (y.lamp n) Z}
    (hx : Primed U p s F m) (hy : Primed V q s F n)
    (G : Bridge B) (mir : Mirror B (yearPolicy p m) (yearPolicy q n))
    (live : Live (m.station U F) r wide) (live' : Live (n.station V F) r' wide)
    (pass : B.Pass wide r r')
    (white : ∀ q, wide q → F.White q)
    (up : ∀ {a b}, wide a → F.supports b → 0 ≤ b → wide (a+b))
    {A : Face} (af : A ⊆ F) (ax : Primed U p s A m) (ay : Primed V q s A n) :
    let st := m.station U F
    let st' := n.station V F
    let v := x.viewer m
    let v' := y.viewer n
    let a := bareSky x U A m
    let a' := bareSky y V A n
    (r'.Lasts st' v' wide a' → (r.wage wide).Bids st v a) ∧
    (r.Lasts st v wide a → (r'.wage wide).Bids st' v' a') := by
  intro st st' v v' a a'
  let X := hx.geo
  let Y := hy.geo
  have : U.CI := ci hx
  have : V.CI := ci hy
  obtain ⟨_, good, _⟩ := live
  obtain ⟨_, good', _⟩ := live'
  have L : Loan B (r.wage wide) (r'.wage wide) a (fun q b => wide q ∧ b = 0) := by
    refine loan_of_pass G X Y hx.age.choose_spec.nonempty (fun h => white _ h.1)
      (fun h => ⟨h,h⟩) (fun h => expand h.2.1 af) ?_
      (fun h s => full (good.earns h.1 s))
      (fun h s => full (good'.earns h.1 s)) ?_
    · rintro q b n g h φ ⟨⟨ray, rfl⟩,_⟩ ⟨hq,rfl⟩ v
      refine ⟨?_, by simp⟩
      induction level v with
      | zero => simpa
      | succ k ih =>
        rw [succ_nsmul, ← add_assoc]
        exact up ih (ray.supports.mono af) ray.nonneg
    · intro q b x u d c y i z s spot
      refine ⟨pass z.1 s spot, ?_⟩
      change i.hom.push (B.L.sub ⊤) = B.R.sub ⊤
      rw [B.L.sub_top, B.R.sub_top, Mor.push_top, i.hom_epic.range]
  have e := mir.escorts_dry ax ay af
  exact ⟨L.back G X Y e.1 (fun _ _ => id), L.forth G X Y e.2 (fun _ _ => id)⟩

variable [Bonanza]

lemma lend {B : Bight (x.harbor U t.face m) (y.harbor V t.face n)}
    (hx : Ready U p s t m) (hy : Ready V q s t n)
    (G : Bridge B) (mir : Mirror B (yearPolicy p m) (yearPolicy q n)) :
    Lends t B := by
  intro Z _ σ r r' ss live sw live' sw' pass
  have bid {A} (h : A ⊆ t.face) := dry_bid hx.xy hy.xy G mir live live' pass
    (fun _ a => a.1) (fun a => a.add) h
  obtain ⟨l,l'⟩ := bid Finset.subset_union_left hx.l hy.l
  obtain ⟨r,r'⟩ := bid Finset.subset_union_right hx.r hy.r
  have a := Bonanza.pair hx ss live
  have c := Bonanza.pair hy ss live'
  constructor
  · intro k
    have u := l' k.left
    have v := r' k.right
    exact ⟨c.left.lasts sw' u, c.right.lasts sw' v, c.lasts sw' u v⟩
  · intro k
    have u := l k.left
    have v := r k.right
    exact ⟨a.left.lasts sw u, a.right.lasts sw v, a.lasts sw u v⟩

lemma ulend {B : Bight (x.harbor U F m) (y.harbor V F n)}
    (hx : Primed U p s F m) (hy : Primed V q s F n)
    (G : Bridge B) (mir : Mirror B (yearPolicy p m) (yearPolicy q n)) :
    ULends B := by
  intro Z _ σ r r' ss hot hot' pass
  have up {a b} (h : σ.Wide a) (sup : F.supports b) (nb : 0 ≤ b) : σ.Wide (a+b) :=
    ⟨white_add h.1 sup nb, h.2.trans_le (by
      exact_mod_cast (le_add_of_nonneg_right (nb σ.hub)))⟩
  obtain ⟨l,r⟩ := dry_bid hx hy G mir hot.live hot'.live pass
    (fun _ h => h.1) up le_rfl hx hy
  exact ⟨fun k => (Bonanza.single hy ss hot'.live).lasts
    (Switch.mono hot'.wavy (fun _ => id) False.elim (fun _ _ => id)) (r k),
    fun k => (Bonanza.single hx ss hot.live).lasts
    (Switch.mono hot.wavy (fun _ => id) False.elim (fun _ _ => id)) (l k)⟩

public theorem line_of_bonanza : Line where
  pack := pack
  expand := widen
  lens hx hy e rep h := by
    obtain ⟨G⟩ := bridge_lens hx.xy hy.xy e h
    have mir := mirror_calendar e h rep
    exact ⟨haul hx hy le_rfl G mir, lend hx hy G mir⟩
  ulens hx hy e rep h := by
    obtain ⟨G⟩ := bridge_lens hx hy e h
    exact ulend hx hy G (mirror_calendar e h rep)
  rise hx hy r := by
    obtain ⟨G⟩ := bridge_rise hx.xy hy.xy r
    exact haul hx hy r.face G (mirror_rise_years hx.xy.geo hx.xy hy.xy r)
  lend_rise hx hy r := by
    obtain ⟨G⟩ := bridge_rise hx.xy hy.xy r
    exact lend hx hy G (mirror_rise_years hx.xy.geo hx.xy hy.xy r)
  urise hx hy r := by
    obtain ⟨G⟩ := bridge_rise hx hy r
    exact ulend hx hy G (mirror_rise_years hx.geo hx hy r)
  sample := low_sample

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
