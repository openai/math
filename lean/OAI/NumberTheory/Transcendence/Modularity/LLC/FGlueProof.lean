module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FGlue
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSpec
public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceSpec
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FCurveFacts
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Modularity.LLC.FFunctions
import OAI.NumberTheory.Transcendence.Modularity.LLC.FStabilizer
import OAI.NumberTheory.Transcendence.Modularity.LLC.FStalks
import OAI.NumberTheory.Transcendence.Modularity.LLC.FContinuity
import OAI.NumberTheory.Transcendence.Modularity.LLC.BAPI
import OAI.NumberTheory.Transcendence.Modularity.LLC.FFiber


noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

open Nat (Primes)
open Arith.Local

variable (q : Primes) (d : ℕ)

/-- Supersingular tower at fixed depth. -/
abbrev ssTower : Frames.{0} q d where
  X m := SS q m
  move r := SS.move r
  move_K {m g} r hk x :=
    (SS.move_eq r (Dom.one le_rfl) (by simpa using (K m).inv_mem hk) x).trans
      (SS.move_id x)
  move_mul _ _ _ := (SS.move_move ..).symm

local instance (m) : Finite ((ssTower q d).X m) := inferInstanceAs (Finite (SS q _))

lemma ssTower_good [Moves] : (ssTower q d).Good := by
  apply Frames.good_of_finite (ssTower q d) (fun _ => SS.move_surjective _)
  intro m n p a b e
  obtain ⟨k,hk⟩ := (SS.move_eq_iff p a b).mp e
  have loc := (mem_K ..).mp k.2 q
  let t := GLAd.single q (k.val q)
  have ht : t ∈ K n := by
    apply (single_mem_K ..).mpr
    rwa [n.depth.trans m.depth.symm]
  let g : Away q := ⟨k.1 * t⁻¹, by
    rw [R.mem_away]
    intro l hl
    obtain rfl : l = q := by simpa using hl
    simp [t]⟩
  have hg : g.1 ∈ K m := (K m).mul_mem k.2 ((K m).inv_mem (K_anti p ht))
  have r : Reach n n g := Dom.k n (K_le m hg)
  exact ⟨g, hg, r, (SS.move_eq r _ (by simpa [g] using ht) _).trans hk⟩

variable {q d} {m n : DLvl q d}

private lemma ssTower_models (x : (ssTower q d).Pt) :
    ∃ A : Markings q d (kBar q), ∀ m, Models (SS.pt (x m)) (A.atLevel m) := by
  apply Markings.exists_realizing _ (fun m => SS.models m.safe (x m))
  intro m n p
  rw [← move_one]
  exact congrArg SS.pt (x.compat p)

private lemma Scale.move_eq {g : Away q} (hs : Scaled m n (Scale.scaled g)) :
    move hs.dom = move (Scale.reach hs) :=
  move_central_mul _ (Scale.factor g)⁻¹

variable [CurveFacts]

private lemma link_mk {g : GLAd} {hs : Scaled m n g} {α : Mark n.lvl (kBar q)}
    {β : Mark m.lvl (kBar q)} {φ : α.E.Hom β.E} (h : BasicLinks α β hs φ)
    (e : (GLAd.detAbs g).val = φ.degree) :
    Links α β hs φ :=
  .mk' h (CurveFacts.deg φ) e.symm

variable [Strata]

private lemma ssTower_marked (q : Primes) (d : ℕ) :
    ∃ s : (ssTower q d).Marked (kBar q),
      ∀ x m, Models (SS.pt (x m)) ((s.A x).atLevel m) := by
  choose A hA using ssTower_models (q := q) (d := d)
  refine ⟨⟨A, ?_, ?_, ?_⟩, hA⟩
  · intro x y hxy
    refine Frames.Pt.ext (funext fun m => SS.pt_injective ?_)
    exact ((hA x m).eq_iff (hA y m)).mpr (hxy m)
  · intro x
    let m : DLvl q d := default
    exact (ss_models (hA x m)).mp (SS.isSS_pt (x m))
  · intro x y g e
    apply AwayLink.exists_link
    intro m n hs
    have t : (move hs.dom).pt (SS.pt (x n)) = SS.pt (y m) := by
      rw [Scale.move_eq hs, ← e, ← x.move (Scale.reach hs)]
      rfl
    obtain ⟨φ,hφ,u⟩ := Models.existsUnique_links_special hs (Scale.here_K g)
      (hA x n) (t.symm ▸ hA y m : Models _ ((A y).atLevel m))
    refine ⟨φ, ⟨hφ.toBasicLinks,hφ.cast_degree.symm⟩,
      fun ψ hψ => u ψ (link_mk (m := m) (n := n) hψ.1 hψ.2)⟩

/-- Jet property of the quaternionic filtration on the stabilizer. -/
def HasJet (x : (ssTower q d).Pt) (T : Arithmetic x.stab) : Prop :=
  ∀ (m : DLvl q d) (s : ℕ) (g : x.stab), g ∈ T.filtration (2 * (s + d)) →
    ∃ (n : DLvl q d) (p : m ≤ n) (r : Reach m n g.val),
      JetEq (wholeMove q r) (wholeMove q (Dom.one p)) (SS.wh (x n)) s

theorem ssTower_arithmetic [Definite.Theory] [Moves] (x : (ssTower q d).Pt) :
    ∃ T : Arithmetic x.stab, HasJet x T := by
  obtain ⟨a,hA⟩ := ssTower_marked q d
  obtain ⟨T,hT⟩ := a.arithmetic x (ssTower_good q d)
  refine ⟨T, ?_⟩
  intro m s g hg
  obtain ⟨n,hs⟩ := Scale.at_level g.val m
  refine ⟨n,hs.le,Scale.reach hs,?_⟩
  obtain ⟨φ,hφ⟩ := a.link (x.mem_stab.mp g.property)
  obtain ⟨δ,hδ⟩ := hT _ g hg φ hφ
  rw [wholeMove, ← Scale.move_eq hs]
  refine jetEq_of_links (hg := hs) m.safe (Scale.den_good g.val) ?_
    (hA x n) (φ := φ) ?_ ⟨δ, by rw [m.depth]; exact hδ.symm⟩
  · rw [Scale.here, inv_inv, central_local_one, Scale.factor_val, Rat.cast_natCast,
      Nat.cast_smul_eq_nsmul, nsmul_one]
  · let A := a.A x
    have hm : (A.mark n).comp (Vec.inc hs.le) = A.mark m :=
      AddMonoidHom.ext (A.compat hs.le)
    change Links (A.atLevel n) ⟨A.E,(A.mark n).comp (Vec.inc hs.le)⟩ hs φ
    rw [hm]
    exact link_mk (hφ.basic hs) hφ.deg

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

open CategoryTheory AlgebraicGeometry
open Nat (Primes)
open Arith Arith.Local

variable {q : Primes} {d : ℕ} {m n : DLvl q d}

/-! ## The family of tubes and its colimit -/

lemma et [Surface.Theory] {g : Away q} (r : Reach m n g) (x : SS q n) :
    (wholeMove q r).EtaleAt x.wh :=
  SS.etale m.safe r (by simp) (m.depth.trans n.depth.symm) x

namespace Reach
variable {g : Away q} (r : Reach m n g)

lemma extra (k : GLq.K q) :
    Reach m n g → Dom m n (depthEmbed q (g,k)) := by
  rw [depthEmbed_apply]
  exact fun r => Dom.mul r (.singleK _ k)

variable [Strata]

lemma extra_pt (k : GLq.K q) {x : SS q n} {y : SS q m}
    (e : x.move r = y) :
    (move (extra k r)).pt x.pt = y.pt := by
  have eq := move_comp_eq r (.singleK _ k) (extra k r)
    (depthEmbed_apply q (g,k)).symm
  rw [← eq, Scheme.pt.pt_comp, ← SS.pt_move, e, ← SS.pt_move,
    ss_K m.safe k.property y]

def extraMap (h : GLq.K q × inertia q) {x : SS q n} {y : SS q m}
    (e : x.move r = y) : tube x.pt ⟶ tube y.pt :=
  Tube.map _ h.2 (extra_pt r h.1 e)

lemma extraMap_one {x : SS q n} {y : SS q m} (e : x.move r = y) :
    extraMap r 1 e = Tube.map (move r) 1 (congrArg SS.pt e) :=
  Tube.map_congr (move_congr (depthEmbed_away ..)) rfl

end Reach

variable [Strata] [Surface.Theory]

variable (q d) in
def tubeFamily :
    (ssTower q d).Family (GLq.K q × inertia q) Scheme.{0} where
  obj x := tube (SS.pt x)
  map r := Reach.extraMap r
  identity {m} x := by
    rw [Reach.extraMap_one]
    exact Eq.trans (Tube.map_congr (move_id _) rfl) (Tube.map_id _)
  compose {l m n g g'} r s h h' x y z e e' := by
    unfold Reach.extraMap
    rw [Tube.map_map]
    refine Tube.map_congr (move_comp_eq _ _ _ ?_) rfl
    exact (map_mul (depthEmbed q) (g,h.1) (g',h'.1)).symm
  iso p x y e := by
    rw [Reach.extraMap_one]
    exact Tube.isIso_map _ _ _ (et (.one p) x)

def tubeSlices (p : Primes) :
    (tubeFamily q d).Slices (coeff p) (SSsys p q d) (SSRep p q d).ρ where
  plain g := MovSys.colimExtra_plain (SSsys p q d) (SSextra p q d) g 1
  slice _ := LinearMap.id
  bij _ := Function.bijective_id
  act r v z := by
    change _ = Et.pullOneC p (Reach.extraMap r 1 (x := z) rfl) _
    rw [Reach.extraMap_one]
    rfl
  extra i h v := by
    have r : Reach i i 1 := .one le_rfl
    refine ⟨Tube.action p (Reach.extra h.1 r) h.2 v,
      (SSRep_incl (i := i) (j := i) p 1 h.1 h.2 (Reach.extra h.1 r) rfl v).symm, fun z => ?_⟩
    exact Tube.action_at p (Reach.extra h.1 r) h.2 v z (Reach.extra_pt r h.1 (SS.move_id z))

/-! ## Continuity and glue -/

variable [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}] [EtLocalBC.{0}]

lemma tubeFamily_continuity {p : Primes} (ne : q ≠ p)
    (x : (ssTower q d).Pt) (A : Arithmetic x.stab) (j : HasJet x A)
    (m : DLvl q d) :
    (tubeFamily q d).Continuity p x m A := by
  intro k v
  have hr : ¬ q.val ∣ p.val ^ k :=
    (q.property.coprime_iff_not_dvd).mp
      ((Nat.coprime_primes q.property p.property).mpr
        (fun e => ne (Subtype.ext e)) |>.pow_right _)
  obtain ⟨s,-,stable⟩ := Tube.jet_stable (SS.pt (x m)) (regular_whole m.safe _) hr v
  refine ⟨2 * (s + d), fun a ha => ?_⟩
  obtain ⟨n,h,r,jet⟩ := j m s a ha
  have e : SS.move r (x n) = x m :=
    (x.move r).trans (by rw [x.mem_stab.mp a.2])
  refine ⟨n,r,e,?_⟩
  change
    (Et.pullTower p 1 (Reach.extraMap r 1 e)).f k v =
    (Et.pullTower p 1 (Reach.extraMap (.one h) 1 (x.compat h))).f k v
  rw [Reach.extraMap_one, Reach.extraMap_one]
  exact stable _ _ _ _ (et r _) (et (.one h) _) jet 1

variable [Definite.Theory] [JLSingle] [Packets] [CurveFacts] [Moves]

lemma stalksGlue (p q : Primes) (ne : q ≠ p) (d : ℕ) :
    StalksGlue q (SSRep p q d) := by
  refine (tubeFamily q d).stalks p (fun f => (Packets.away_ai f _).smooth)
    (ssTower_good q d) ne.symm default ?_ (tubeSlices (q := q) (d := d) p)
  intro x
  obtain ⟨A,h⟩ := ssTower_arithmetic x
  exact ⟨A,tubeFamily_continuity ne x A h _⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Supersing

public theorem SSFGlue.assemblyStep
    [Definite.Theory] [JLSingle] [Packets] [CurveFacts] [Moves] [Strata]
    [Surface.Theory] [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}] [EtLocalBC.{0}] :
    SSFGlue where
  functions q := by
    have G := ssTower_good q 1
    let m : DLvl q 1 := default
    obtain ⟨x,-⟩ := G.surj m (Classical.ofNonempty : SS q m)
    have : Nonempty (ssTower q 1).Pt := ⟨x⟩
    exact Frames.functions _ (fun f => (Packets.away_ai f _).smooth) G
      (fun y => (ssTower_arithmetic y).nonempty)
      (ssFunSys q) (fun _ => LinearEquiv.refl _ _) (fun _ _ _ => rfl)
  stalks := stalksGlue

end OAI.NumberTheory.Transcendence.Modularity.LLC
