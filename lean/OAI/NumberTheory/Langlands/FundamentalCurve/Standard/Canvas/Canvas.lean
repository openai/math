module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Sail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.TokenCard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.PhaseConstruction
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Ramp
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique

/-!
# Reading the phase label in a vault

The phase signal's value also lives on the spectrum used for the
splitting argument. We apply `Sail`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
open Shadow Shape CategoryTheory Sites Recovery
open PrimeSpectrum Set Filter Topology
open scoped Classical

variable {k : Type} [Field k] {C : Canvas k} {S : Cof}

/- Like Signal.value, but not on a chart space. -/
namespace Events
variable {E : C.Events} {u : C.Dial}
variable {R : Type} [CommRing R] (i : R →+* C.d.R)

def Fits (E : C.Events) (S : Cof) (u : C.Dial) (i : R →+* C.d.R)
    (p : PrimeSpectrum R) (x : C.GroupAt S) :=
  ∀ ⦃d⦄, E.reg S d → ∀ z, i z = u d → z ∉ p.asIdeal → x ∈ closure (C.proj S '' d)

variable (t : E.Tests S u) (hi : Function.Injective i)
include t hi

theorem has (p : PrimeSpectrum R) : ∃ x, Fits E S u i p x := by
  let J := {d // E.reg S d ∧ ∃ z, i z = u d ∧ z ∉ p.asIdeal}
  refine (isCompact_univ.inter_iInter_nonempty
    (s := univ) (fun d : J => closure (C.proj S '' d.val))
    (fun _ => isClosed_closure) ?_).imp (fun x h d m z e hz => mem_iInter.mp h.2 ⟨d,m,z,e,hz⟩)
  intro s
  let l := s.toList.map Subtype.val
  have keys : ∀ d ∈ l, E.reg S d ∧ ∃ z, i z = u d ∧ z ∉ p.asIdeal := by
    intro d h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact j.property
  refine (t.meets l (fun _ h => (keys _ h).1) ?_).elim (fun g hg =>
    ⟨C.proj S g,trivial,mem_iInter₂.mpr fun d hd => subset_closure
      ⟨g,hg _ (List.mem_map_of_mem (Finset.mem_toList.mpr hd)),rfl⟩⟩)
  have m : (l.map u).prod ∈ p.asIdeal.primeCompl.map i :=
    list_prod_mem (fun a h => by
      obtain ⟨_,m,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,z,e,h⟩ := keys _ m
      exact ⟨_,h,e⟩)
  obtain ⟨z,hz,e⟩ := m
  exact fun h => hz ((hi (e.trans (h.trans (map_zero i).symm))).symm ▸ p.asIdeal.zero_mem)

variable (r : ∀ d, E.reg S d → u d ∈ range i)
include r

omit hi in
theorem thin {p x} (hx : Fits E S u i p x) {V} (hV : V ∈ 𝓝 x) :
    ∃ d, E.reg S d ∧ ∃ z, i z = u d ∧ z ∉ p.asIdeal ∧ closure (C.proj S '' d) ⊆ V := by
  obtain ⟨U,m,c,j⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨a,e,b,w⟩ := E.basis isOpen_interior (mem_interior_iff_mem_nhds.mpr m)
  obtain ⟨z,h⟩ := r _ e
  refine ⟨_,e,z,h,?_,(closure_minimal (image_preimage_subset _ _ |>.trans (w.trans interior_subset)) c).trans j⟩
  intro hz
  have hh := hx (E.compl e) (1-z) (by rw [map_sub,map_one,h,t.compl e])
    (fun h => p.isPrime.one_notMem (by simpa using p.asIdeal.add_mem h hz))
  exact (closure_compl (s := a) ▸ closure_mono
    (show _ ⊆ aᶜ from image_preimage_subset _ _) hh) b

omit hi in
theorem unique {p x y} (hx : Fits E S u i p x) (hy : Fits E S u i p y) : x = y := by
  by_contra n
  obtain ⟨_,m,z,e,g,j⟩ := thin i t r hx (isOpen_compl_singleton.mem_nhds
    (show x ∈ {y}ᶜ from n))
  exact j (hy m z e g) rfl

theorem listens :
    ∃ f : C(PrimeSpectrum R,C.GroupAt S), ∀ p, Fits E S u i p (f p) := by
  choose f hf using has i t hi
  refine ⟨⟨f,continuous_iff_continuousAt.mpr (fun p V h => ?_)⟩,hf⟩
  obtain ⟨_,m,z,e,g,j⟩ := thin i t r (hf p) h
  exact mem_map.mpr (mem_of_superset ((basicOpen z).isOpen.mem_nhds
    (show p ∈ basicOpen z from g)) (fun q b => j (hf q m z e b)))

end Events

variable [MetricSpace C.d.R]

abbrev RightClimate (C : Canvas k) [MetricSpace C.d.R] (S : Cof) :=
  Climate (C.surface S) ⟨⟨.gen,0⟩,trivial⟩ C.K

/-- Compatibility conditions for climate supplied on right. -/
structure Clear (c : C.RightClimate S) : Prop where
  ice {w x} : C.D.sc.rat x → x ∈ C.d.onWord w → x ∈ c.ice w
  turn (g) {x} : C.D.sc.rat x → c.tr g x = C.D.sc.tr (1,g) x
  keep : ∀ g ∈ C.D.circles.fixers S.val, c.Retained g

namespace Clear

variable {c : C.RightClimate S} (h : Clear c) (b : C.Baton)


include h

open Cardinal in
theorem held (l : b.lab.Flag S S) {d} (m : b.lab.reg S d) :
    l.u d ∈ c.vault ∧ l.u d ∈ c.ice {l.i} := by
  have ul := b.lab.unary l.stock S
  have hard := ul.hard m
  have ice := h.ice hard.rat (ul.mem m)
  refine ⟨⟨⟨_,ice⟩,?_⟩,ice⟩
  intro t y hy g
  obtain ⟨n,fresh⟩ := b.lab.fresh b.solid S ((insert l.i t : Finset _) : Set C.pool.I)
    ((mk_fintype _).trans_lt (natCast_lt_aleph0.trans
      (aleph0_lt_continuum.trans C.pool.large)))
  simp at fresh
  obtain ⟨w,r⟩ := b.lab.pair l.stock n.stock (Ne.symm fresh.1) S
  let a : Kept C.E S.val := ⟨⟨.gen,0⟩,trivial⟩
  let W := b.solid.room
  have e {x} (m : C.Hard S x) : (W.model a.val).move 1 (W.face a.val () x) = x :=
    ((W.model a.val).move_one _).trans ((W.face_gen ..).trans (C.D.sc.tr_one m.rat))
  rw [← e hard]
  refine W.centralize a () hard 1 (r.backward m) ?_
  rintro _ (⟨_,j,rfl⟩|⟨_,j,rfl⟩)
  · have v := b.solid.hard (r.scalar j)
    obtain ⟨x,_,eq⟩ := b.lab.write_ratio b.solid (by rfl) l n r j
    exact ⟨v, by rw [e v,← eq]; exact g x⟩
  · have q := b.lab.unary n.stock S
    refine ⟨q.hard j,?_⟩
    rw [e (q.hard j)]
    exact C.d.commute (q.mem j) (c.supp hy) (by simpa using fresh.2)


variable {b} (l : b.lab.Flag S S)

theorem captured (d) (m : b.lab.reg S d) : l.u d ∈ range c.vault.subtype :=
  ⟨⟨_,(h.held b l m).1⟩,rfl⟩

def mark (_h : Clear c) (l : b.lab.Flag S S) (x : c.Sky) :=
  (Events.has c.vault.subtype (b.lab.unary l.stock S).toTests Subtype.val_injective x).choose

theorem here (x) : b.lab.toEvents.Fits S l.u c.vault.subtype x (h.mark l x) :=
  (Events.has _ (b.lab.unary l.stock S).toTests Subtype.val_injective x).choose_spec

theorem small : c.On {l.i} (h.mark l) := by
  have v := (b.lab.unary l.stock S).toTests
  obtain ⟨f,hf⟩ := Events.listens
    (c.vault.subtype.comp (c.pal {l.i}).subtype) v
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun d m => ⟨⟨⟨_,(h.held b l m).1⟩,(h.held b l m).2⟩,rfl⟩)
  refine ⟨_,f.continuous,fun x => Events.unique _ v (h.captured l) ?_ (h.here l x)⟩
  intro d m z e hz
  exact hf _ m ⟨z,(show z.val ∈ _ from e.symm ▸ (h.held b l m).2)⟩ e hz


theorem eq {x y} (hx : b.lab.toEvents.Fits S l.u c.vault.subtype x y) : h.mark l x = y :=
  Events.unique _ (b.lab.unary l.stock S).toTests (h.captured l) (h.here l x) hx

theorem orbit (g x) : h.mark l (c.orb g x) = h.mark l x * (C.proj S g)⁻¹ := by
  refine h.eq l (fun d m z e hz => ?_)
  have v := b.lab.unary l.stock S
  have r := h.here l x (b.lab.slide g⁻¹ m) (c.spin g z)
    (by change c.tr g (c.vault.subtype z) = _
        rw [e,h.turn _ (v.hard m).rat,v.cov m]) hz
  exact map_mem_closure (f := fun a => a * (C.proj S g)⁻¹) (by fun_prop) r
    (by rintro _ ⟨k,m,rfl⟩; exact ⟨_,m,by simp⟩)

private abbrev shift (l : b.lab.Flag S S) (p : C.Rows (.right S)) :=
  l.pull b.solid (by rfl) _ (C.now p)

private theorem moved (p) (x) : h.mark (shift l p) x = h.mark l (c.fog p x) := by
  refine (h.eq l (fun d m z e hz => h.here (shift l p) x m (c.push p z) ?_ hz)).symm
  change rmap _ _ p (c.vault.subtype z) = C.d.move _ (C.D.sc.tr 1 (l.u d))
  rw [e,C.D.sc.tr_one ((b.lab.unary l.stock S).hard m).rat]
  rfl


theorem near (x) {U} (m : U ∈ 𝓝 (h.mark l x)) :
    ∃ d, b.lab.reg S d ∧ ∃ z, c.vault.subtype z = l.u d ∧ z ∉ x.asIdeal ∧
      ∀ g ∈ d, C.proj S g ∈ U := by
  obtain ⟨_,v,_,e,n,j⟩ := Events.thin _ (b.lab.unary l.stock S).toTests
    (h.captured l) (h.here l x) m
  exact ⟨_,v,_,e,n,fun g ng => j (subset_closure ⟨g,ng,rfl⟩)⟩

variable (k' : b.lab.Flag S S)

theorem ratio {w} (r : b.lab.Pair S l.i k'.i l.u k'.u w) (x) :
    b.lab.toEvents.Fits S w c.vault.subtype x (h.mark l x * (h.mark k' x)⁻¹) := by
  intro d m z e hz
  apply mem_closure_iff_nhds.mpr
  intro V v
  obtain ⟨_,j,_,t,p⟩ := mem_nhds_prod_iff.mp
    ((continuous_fst.mul continuous_snd.inv).continuousAt
      (x := (h.mark l x,h.mark k' x)) v)
  obtain ⟨_,a,y,i,my,t₁⟩ := h.near l x j
  obtain ⟨_,a',y',i',my',t₂⟩ := h.near k' x t
  have nz : y*y'*z ≠ 0 := by
    have n : y*y'*z ∉ x.asIdeal := x.isPrime.mul_notMem (x.isPrime.mul_notMem my my') hz
    exact fun e => n (e.symm ▸ x.asIdeal.zero_mem)

  obtain ⟨g,u,g',u',r⟩ := r.ratio a a' m (by
    rw [← i,← i',← e]; exact fun n => nz (Subtype.ext n))
  exact ⟨_, @p (C.proj S g,C.proj S g') ⟨t₁ g u,t₂ g' u'⟩,⟨_,r,by simp⟩⟩

theorem duo (n : l.i ≠ k'.i) :
    ∃ z : C(PrimeSpectrum ((C.surface S).word {l.i,k'.i}), C.GroupAt S), ∀ x,
      z (comap ((C.surface S).word _).val.toRingHom (c.song x)) =
        h.mark l x * (h.mark k' x)⁻¹ := by
  obtain ⟨w,r⟩ := b.lab.pair l.stock k'.stock n S
  let j := c.vault.subtype.comp (c.view.comp ((C.surface S).word {l.i,k'.i}).val.toRingHom)
  have ok d (m : b.lab.reg S d) : w d ∈ range j := by
    obtain ⟨x,u,e⟩ := b.lab.write_ratio b.solid (by rfl) l k' r m
    exact ⟨⟨x,u⟩,e⟩
  obtain ⟨z,f⟩ := Events.listens j r.toTests
    (Subtype.val_injective.comp (c.view_inj.comp Subtype.val_injective)) ok
  exact ⟨z,fun x => Events.unique _ r.toTests ok (f _) (fun _ m y =>
    h.ratio l k' r x m (c.view y.val))⟩

theorem edge_ne (n : l.i ≠ k'.i) (x) :
    Lab.edge b.solid (by rfl) l k' (c.song x) =
      h.mark l x * (h.mark k' x)⁻¹ := by

  obtain ⟨_,r⟩ := b.lab.pair l.stock k'.stock n S
  let s := Lab.relative b.solid (by rfl) l k' r
  rw [Lab.edge_eq_relative _ _ _ _ r]
  exact s.eq (fun d m q => h.ratio l k' r x m (c.view (s.elt d)) (s.read m) q)

open Cardinal in
theorem edge (x) :
    Lab.edge b.solid (by rfl) l k' (c.song x) =
      h.mark l x * (h.mark k' x)⁻¹ := by
  by_cases n : l.i = k'.i
  · obtain ⟨a,g⟩ := b.lab.fresh b.solid S {k'.i}
      (by rw [mk_singleton]; exact one_lt_aleph0.trans (aleph0_lt_continuum.trans C.pool.large))
    have d : a.i ≠ k'.i := g
    rw [← Lab.edge_mul _ _ l a k',ContinuousMap.mul_apply,h.edge_ne l a (n ▸ d.symm),
      h.edge_ne _ _ d,mul_assoc,inv_mul_cancel_left]
  · exact h.edge_ne l k' n x


variable (b)

omit h [MetricSpace C.d.R] in
abbrev rightLaw (b : C.Baton) (S : Cof) :
    TransLaw (C.surface S).stack (C.GroupAt S) :=
  b.phases.card.label.T ⟨.right S⟩

theorem gauge (p) (x) :
    (rightLaw b S).trans ((originBridge _).row p) (c.song x) =
      h.mark (b.anchor S) x * (h.mark (b.anchor S) (c.fog p x))⁻¹ := by
  refine (b.phases.trans_right ..).trans ?_
  erw [Record.Chord.law_trans]
  dsimp only [originBridge]
  unfold Record.Chart.step
  erw [Record.Chord.run_gen]
  change (Lab.edge b.solid (by rfl) (shift (b.anchor S) p) (b.anchor S) (c.song x))⁻¹ = _
  rw [h.edge,h.moved,mul_inv_rev,inv_inv]

theorem sail :
    Nonempty (c.Sail (originBridge _) (rightLaw b S)) := by
  let l := b.anchor S
  refine ⟨⟨C.proj S,C.D.circles.proj_surjective _,?_,{l.i},_,h.small l,h.orbit l,h.gauge b,?_⟩⟩
  · intro G _ _ _ _ φ ok
    exact ⟨C.D.circles.lift _ φ ((C.D.circles.factors_iff _ φ).mpr
      (fun g f => ok g (h.keep _ f))),fun _ => rfl⟩
  · intro p q
    rw [Finset.map_singleton,Finset.map_singleton, Finset.singleton_union]
    intro d
    obtain ⟨z,v⟩ := h.duo (shift l p) (shift l q) (Finset.disjoint_singleton.mp d)
    exact ⟨z,fun x => (v x).trans (by rw [h.moved,h.moved])⟩


theorem universal (s : c.Splits) : Universal (rightLaw b S) :=
  s.universal _ _ (h.sail b).some

end Clear

omit [MetricSpace C.d.R]

private theorem plainTag {D : Sites.Display k} [IsSite D] {G : Type} [Group G]
    (d : Deck D G) (h : SimpleSite D) :
    letI : TopologicalSpace G := ⊥
    ∀ T : TransLaw d.quot G, (∀ {X Y} (f : X ⟶ Y) x, T.trans f x = (d.tag f)⁻¹) →
    Universal T := by
  let : TopologicalSpace G := ⊥
  rintro ⟨tr,id,mul⟩ t
  have e : @tr = @d.canonical.trans := by funext X Y f; ext x; exact t f x
  subst tr
  exact d.universal h

theorem Baton.universal (b : C.Baton)
    (plain : ∀ i : Shape, ok i .left → SimpleSite (C.stage i).stack)
    (right : ∀ S, Universal (Clear.rightLaw b S)) :
    b.phases.card.label.Universal := by
  rintro (⟨_|S|S⟩)
  · exact plainTag (C.deck ⟨.left⟩).deck (plain .left trivial)
      (b.phases.card.label.T ⟨.left⟩) (b.phases.tags.trans (i := ⟨.left⟩) trivial)
  · exact plainTag (C.deck ⟨.mid S⟩).deck (plain (.mid S) trivial)
      (b.phases.card.label.T ⟨.mid S⟩) (b.phases.tags.trans (i := ⟨.mid S⟩) trivial)
  · exact right S

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
