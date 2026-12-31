module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack.Full
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate.Edge
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.FoldBasic

/-!
# The approximation step

For readings f indexed by frames on the sky (vault spectrum) we seek
extension to each door. We use compactness in lieu of approximating
explicitly. It suffices: if z,z' are two sky points generizing a common
x on a door, show their readings there agree.

The key property of f is a synchronization of fluctuations. For two
disjoint placements and two frames, if the same situation holds on their
union (two sky points with a common specialization on that word, visible
on both doors), the fluctuations between the two sky points are small
in one frame iff small in the other, in an entourage sense (Lock).

* Trap. Take event e on placement q where all readings are close. Looking
  against an auxiliary placement p, if we control reading at p by an
  event b we're able to ensure e by a further test entirely observable
  on their union! Indeed the joint event b and closer-than-e has no common
  specialization with b and off-e where all q keys are visible (else
  Lock, using some visible door of p). By CRT this produces an observable
  gate, killed on our small event inside b, but full on b and off-e.
* Forcing. Rename original w, trap pair p,q, extra placement v. Use blade
  forcing e. Float z and z' across blade (ring map on portion of vault,
  lift further by generalization), thus leaving w values fixed and forcing e
  true. We have common specializations of this pair on w,v (via folding on x)
  and v,q (via blade on x), agreeing on v. Thus choose visible doors at v,q;
  by Lock twice rough agreement at q forces rough agreement at v then w,
  as desired.
-/

/-!
## Forcing a small reading through compression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack
open Sites CategoryTheory Shadow Ajar
open PrimeSpectrum TopologicalSpace Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k} {b : Bridge D E}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor E G} {I : Type} [Fintype I]
variable {R S T : Rack Q b.X I}

variable [IsSite E]
variable {a : N} [MetricSpace (m a).R] {K : Type} [Group K] [TopologicalSpace K]
variable {c : Climate D a K}

open Climate Sample Topology
open Filter hiding comap map

section
variable {A B : Type} [CommRing A] [CommRing B]

theorem lift_specialization (f : A →+* B) {Z} (h : IsClosed Z)
    {x} (m : x ∈ closure (comap f '' Z)) : ∃ y ∈ Z, comap f y ⤳ x := by
  obtain ⟨I,rfl⟩ := (isClosed_iff_zeroLocus_ideal _).mp h
  have p : x ∈ zeroLocus (I.comap f) :=
    closure_minimal (by rintro _ ⟨_,g,rfl⟩; exact Ideal.comap_mono g) (isClosed_zeroLocus _) m
  obtain ⟨q,l,t,w⟩ := x.asIdeal.exists_ideal_comap_le_prime I p
  exact ⟨⟨q,t⟩,l,(le_iff_specializes ..).mp w⟩

theorem extend_specializing (f : A →+* B) (d : DenseRange (comap f))
    {X : Type*} [TopologicalSpace X]
    {g : PrimeSpectrum B → X} (cg : Continuous g)
    {U} (h : ∀ x ∈ U, ∀ y z, comap f y ⤳ x → comap f z ⤳ x → g y = g z) :
    ∃ k : PrimeSpectrum A → X, ContinuousOn k U ∧
      ∀ y, comap f y ∈ U → k (comap f y) = g y := by
  choose y _ e using fun x => lift_specialization f isClosed_univ
    (x := x) (by rw [image_univ]; exact d x)
  refine ⟨g ∘ y, continuousOn_iff_isClosed.mpr (fun C cl =>
    ⟨closure (comap f '' (g ⁻¹' C)), isClosed_closure, ?_⟩),
    fun z m => h _ m _ z (e _) le_rfl⟩
  ext x; constructor
  · rintro ⟨m,u⟩
    exact ⟨(e x).mem_closed isClosed_closure (subset_closure ⟨_,m,rfl⟩),u⟩
  · rintro ⟨m,u⟩
    obtain ⟨z,q,t⟩ := lift_specialization f (cl.preimage cg) m
    exact ⟨show g (y x) ∈ C from h x u _ z (e _) t ▸ q,u⟩

theorem door_closed {a : A} (h : IsIdempotentElem a) : IsClosed (door a) := by
  rw [← isOpen_compl_iff]
  exact (show (door a)ᶜ = door (1-a) by ext; exact (basic_compl h).symm) ▸ openDoor _

/-- A gate in A killing event H and dividing event r whenever H,r have
no common specialization after inverting finitely many generic units. -/
theorem make_gate (f : A →+* B) {H r} (h : IsIdempotentElem H) (q : IsIdempotentElem r)
    {a} (u : IsUnit (f a))
    (e : ∀ x ∈ door a, ∀ y ∈ door H, ∀ z ∈ door r, comap f y ⤳ x → ¬ comap f z ⤳ x) :
    ∃ g, f g * H = 0 ∧ f g ∣ r := by
  obtain ⟨g,k,n,w⟩ := separate f h q a (fun x m i j => by
    obtain ⟨y,b,t⟩ := lift_specialization f (door_closed h) i
    obtain ⟨z,c,l⟩ := lift_specialization f (door_closed q) j
    exact e x m y b z c t l)
  rw [sub_mul,sub_eq_zero] at w
  refine ⟨g,k,((u.pow n).dvd_mul_left).mp ?_⟩
  rw [w]; exact dvd_mul_right _ _

end

variable {y : Finset P.I}

abbrev pairWord (y) (p q : D.Rows) := D.word (spot p y ∪ spot q y)

abbrev Sound.leftPins (s : R.Sound c y) (p q) : (R.move p).Pins (pairWord y p q) :=
  (s.pins p).mono (D.word_mono Finset.subset_union_left)

abbrev Sound.rightPins (s : R.Sound c y) (p q) : (R.move q).Pins (pairWord y p q) :=
  (s.pins q).mono (D.word_mono Finset.subset_union_right)

/-- Comparing positions p and q between a pair of samples, via a common
specialization on their union where both keys are visible. -/
def Sound.Meet (s : R.Sound c y) (p : D.Rows) (i : I) (q : D.Rows) (j : I) (z z' : c.Sky) : Prop :=
  ∃ x, x ∈ door ((s.leftPins p q).nib i) ∧ x ∈ door ((s.rightPins p q).nib j) ∧
    proj _ (c.song z) ⤳ x ∧ proj _ (c.song z') ⤳ x

def Sound.Lock (s : R.Sound c y) (l : D.Rows → I → c.Sky → G) (U V : Set G) : Prop :=
  ∀ p i q j z z', Disjoint (spot p y) (spot q y) → s.Meet p i q j z z' →
    ((l p i z)⁻¹ * l p i z' ∈ V → (l q j z)⁻¹ * l q j z' ∈ U) ∧
    ((l q j z)⁻¹ * l q j z' ∈ V → (l p i z)⁻¹ * l p i z' ∈ U)

/-- A vault-label array with orbital invariance and synchronized fluctuations. -/
structure Fleet (R : Rack Q b.X I) (c : Climate D a K) (y : Finset P.I) where
  s : R.Sound c y
  val : D.Rows → I → c.Sky → G
  on (p i) : c.On (spot p y) (val p i)
  orb (p i g z) : val p i (c.orb g z) = val p i z
  lock (U) : U ∈ 𝓝 (1:G) → ∃ V ∈ 𝓝 (1:G), s.Lock val U V

namespace Fleet

private theorem tighten {U} (h : U ∈ 𝓝 (1:G)) :
    ∃ V ∈ 𝓝 (1:G), ∀ x ∈ V, ∀ y ∈ V, x*y ∈ U ∧ x⁻¹*y ∈ U := by
  have : ∀ᶠ p in 𝓝 ((1:G),(1:G)), p.1*p.2 ∈ U ∧ p.1⁻¹*p.2 ∈ U :=
    Eventually.and (continuous_mul.continuousAt.preimage_mem_nhds (by simpa))
      ((continuous_fst.inv.mul continuous_snd).continuousAt.preimage_mem_nhds (by simpa))
  obtain ⟨V,v,W,w,t⟩ := mem_nhds_prod_iff.mp this
  exact ⟨_,inter_mem v w, fun x a y b => t (a := (x,y)) ⟨a.1,b.2⟩⟩

variable (f : Fleet R c y)

abbrev Near (p) (U : Set G) (z z') :=
  ∀ i, (f.val p i z)⁻¹ * f.val p i z' ∈ U

variable [MetrizableSpace G] [IsTopologicalRing (m a).R] [Debit (m a).R]

theorem event (p z) {U} (h : U ∈ 𝓝 (1:G)) :
    ∃ b, b ∈ c.pal (spot p y) ∧ IsIdempotentElem b ∧ (∀ g, c.spin g b = b) ∧ z ∈ door b ∧
      (∀ r ∈ door b, ∀ t ∈ door b, f.Near p U r t) ∧
      ∃ V ∈ 𝓝 (1:G), ∀ r, f.Near p V z r → r ∈ door b := by
  obtain ⟨N,n,t⟩ := tighten h
  obtain ⟨C,m,cl,g⟩ := exists_mem_nhds_isClosed_subset n
  let x r i := (f.val p i z)⁻¹ * f.val p i r
  have hx : c.On (spot p y) x := on_pi (fun i => (f.on p i).post (continuous_const.mul continuous_id))
  let W : Set (I → G) := ⋂ i, (fun v => v i) ⁻¹' interior C
  obtain ⟨b,bp,bi,u,e,l⟩ := hx.event (show IsOpen W from
    isOpen_iInter_of_finite (fun _ => isOpen_interior.preimage (continuous_apply _)))
  have yes r (a : f.Near p (interior C) z r) : r ∈ door b := u r (mem_iInter.mpr a)
  have far r (a : r ∈ door b) (i) : x r i ∈ N :=
    g (closure_minimal (fun v s => show v i ∈ C from interior_subset (iInter_subset _ i s))
      (cl.preimage (continuous_apply i)) (e r a))
  refine ⟨b,bp,bi,fun g => l g (fun _ => funext fun _ => by dsimp [x]; rw [f.orb]),
    yes z (fun _ => by rw [inv_mul_cancel]; exact mem_interior_iff_mem_nhds.mpr m),
    fun r a s d i => ?_, _,interior_mem_nhds.mpr m,yes⟩
  simpa [x,mul_assoc] using (t _ (far r a i) _ (far s d i)).2

theorem trap [Nontrivial c.vault] {p q : D.Rows} (d : Disjoint (spot p y) (spot q y))
    {U} (h : U ∈ 𝓝 (1:G)) :
    ∃ t : c.Trap (spot p y) (spot q y), ∀ r ∈ door t.E, ∀ s ∈ door t.E, f.Near q U r s := by
  let z : c.Sky := Classical.ofNonempty
  obtain ⟨e,ep,ei,_,_,good,V,v,yes⟩ := f.event q z h
  obtain ⟨N,n,t⟩ := tighten v
  obtain ⟨L,l,lock⟩ := f.lock N n
  obtain ⟨b,bp,bi,bf,bz,bl,_⟩ := f.event p z l
  obtain ⟨r,_,ri,_,rz,rn,_⟩ := f.event q z n
  have pos : b*r ≠ 0 :=
    nz_of_basic (show z ∈ door (b*r) by rw [door_mul]; exact ⟨bz,rz⟩)
  let F := c.view.comp (pairWord y p q).val.toRingHom
  let key := (f.s.rightPins p q).nib
  have u : IsUnit (F (∏ j, key j)) := by
    rw [map_prod,IsUnit.prod_iff]
    exact fun j _ => f.s.vault_unit q j
  obtain ⟨g,k,fac⟩ := make_gate F (bi.mul ri) (bi.mul ei.one_sub) u (by
    intro x m w a s d' g h
    rw [door_mul] at a d'
    refine (basic_compl ei).mp d'.2 (yes s (fun j => ?_))
    obtain ⟨i,hx⟩ := (f.s.leftPins p q).cover x
    have jx : x ∈ door (key j) := fun hj =>
      m (x.asIdeal.mem_of_dvd (Finset.dvd_prod_of_mem key (Finset.mem_univ j)) hj)
    have k := (lock p i q j w s d ⟨x,hx,jx,g,h⟩).1 (bl w a.1 s d'.1 i)
    simpa [mul_assoc] using (t _ (rn z rz w a.2 j) _ k).1)
  exact ⟨⟨b,e,b*r,g.val,bp,ep,g.property,bi,ei,bf,pos,by rw [← mul_assoc,bi.eq],k,fac⟩,good⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack.Fleet

end
end

/-!
## Extending readings along generalizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack
open Sites CategoryTheory Shadow Ajar
open PrimeSpectrum TopologicalSpace Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k} {b : Bridge D E}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor E G} {I : Type} [Fintype I]
variable {R S T : Rack Q b.X I}

variable [IsSite E]
variable {a : N} [MetricSpace (m a).R] {K : Type} [Group K] [TopologicalSpace K]
variable {c : Climate D a K}

open Climate Sample Topology
open Filter hiding comap map

def Floats (j : c.vault →+* (m a).R) (z z' : c.Sky) : Prop :=
  ∀ u v : c.vault, j u = v.val → z ∈ door v → z' ∈ door u

theorem float (j : c.vault →+* (m a).R) (z : c.Sky) : ∃ z', Floats j z z' := by
  let S := z.asIdeal.primeCompl.map c.vault.subtype
  have nz : (0 : (m a).R) ∉ S := by
    rintro ⟨x,m,e⟩; exact m ((show x = 0 from Subtype.ext e) ▸ z.asIdeal.zero_mem)
  obtain ⟨p,h,_,d⟩ := Ideal.exists_le_prime_disjoint ⊥ (S.comap j)
    (disjoint_left.mpr (fun u m => by
      change u = 0 at m; change j u ∉ S; rwa [m,map_zero]))
  exact ⟨⟨p,h⟩,fun u v e m => disjoint_right.mp d ⟨v,m,e.symm⟩⟩

variable {j : c.vault →+* (m a).R} {z z' : c.Sky}

theorem Floats.force (h : Floats j z z') {u} (e : j u = 1) : z' ∈ door u :=
  h u 1 e (inside_map (f := RingHom.id _) (by simp) z)

theorem Floats.compare (h : Floats j z z') {A : Type} [CommRing A]
    (r s : A →+* c.vault) (e : ∀ u, j (r u) = (s u).val) :
    comap r z' ⤳ comap s z :=
  (le_iff_specializes ..).mp (fun u m => not_not.mp (fun t => h _ _ (e u) t m))

theorem Floats.down (h : Floats j z z') {x} (k : c.song z ⤳ x) (A : Sub D)
    (s : A →+* D.Chart) (e : ∀ u, D.read a (s u) = j (c.view u.val)) :
    proj A (c.song z') ⤳ comap s x :=
  (h.compare (c.view.comp A.val.toRingHom) (c.view.comp s) (fun u => (e u).symm)).trans
    (k.map (continuous_comap s))

theorem Floats.rd (h : Floats j z z') {M : Type} [TopologicalSpace M] [T1Space M]
    {w} {g : c.Sky → M} (r : c.On w g) (fix : ∀ u ∈ c.pal w, j u = u.val) : g z = g z' := by
  obtain ⟨f,a,e⟩ := r
  rw [← e,← e]
  exact ((h.compare (c.pal w).subtype _ (fun u => fix _ u.property)).map a).eq.symm

variable {y : Finset P.I} {p : D.Rows} {i : I} {x : PrimeSpectrum D.Chart}

theorem Sound.chain (s : R.Sound c y) (m : x ∈ (R.move p i).dom) (q r)
    (k : c.Blade (spot r y) (spot q y) (spot p y))
    (e : c.song z ⤳ x) (e' : c.song z' ⤳ x)
    {a b} (u : Floats k.rho z a) (v : Floats k.rho z' b) :
    ∃ j l, s.Meet p i q j a b ∧ s.Meet q j r l a b := by
  let f := k.fold.map.toRingHom.comp (pairWord y p q).val.toRingHom
  obtain ⟨j,hj⟩ := (s.rightPins p q).cover (comap f x)
  obtain ⟨l,hl⟩ := (s.rightPins q r).cover (comap k.map x)
  refine ⟨j,l,⟨_,?_,hj,u.down e _ f (fun u => k.via_fold _ u.property),
    v.down e' _ f (fun u => k.via_fold _ u.property)⟩,
    ⟨_,?_,hl,u.down e _ k.map (fun _ => k.via_map _ _),
      v.down e' _ k.map (fun _ => k.via_map _ _)⟩⟩
  · change x ∈ door (k.fold.map ((R.move p).pin i))
    rw [k.fixes.map (s.pins p i) subset_rfl]
    exact m
  · rw [door_pre,k.map_fold _ (s.pins q j)]
    exact hj

namespace Fleet
variable [MetrizableSpace G] [IsTopologicalRing (m a).R] [Debit (m a).R] [Nontrivial c.vault]
variable (f : Fleet R c y)

theorem tiny (ready : c.Ready) (m : x ∈ (R.move p i).dom)
    (e : c.song z ⤳ x) (e' : c.song z' ⤳ x) {U} (h : U ∈ 𝓝 (1:G)) :
    (f.val p i z)⁻¹ * f.val p i z' ∈ U := by
  obtain ⟨V,v,lock⟩ := f.lock U h
  obtain ⟨L,l,lock'⟩ := f.lock V v

  obtain ⟨q,d⟩ := fresh_spot D (spot p y) y
  obtain ⟨r,g⟩ := fresh_spot D (spot p y ∪ spot q y) y
  obtain ⟨s,t⟩ := fresh_spot D (spot p y ∪ spot q y ∪ spot r y) y
  simp only [Finset.disjoint_union_left] at g t
  obtain ⟨w,near⟩ := f.trap t.2.symm l
  obtain ⟨k,cut⟩ := ready.force _ _ (spot q y) (spot p y) t.2.symm
    (Finset.disjoint_union_left.mpr ⟨t.1.2.symm,g.2.symm⟩)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨t.1.1.symm,g.1.symm⟩,
      d.symm⟩) w

  obtain ⟨a,A⟩ := float k.rho z
  obtain ⟨b,B⟩ := float k.rho z'
  obtain ⟨j,i',c₁,c₂⟩ := f.s.chain m q r k e e' A B
  rw [A.rd (f.on p i) (fun _ => k.fixed),B.rd (f.on p i) (fun _ => k.fixed)]
  exact (lock _ _ _ _ _ _ d c₁).2 ((lock' _ _ _ _ _ _ g.2 c₂).2
    (near _ (A.force cut) _ (B.force cut) i'))

/-- Extend a synchronic reading to the chart, at every prime where its key is visible. -/
theorem extend (ready : c.Ready) (p i) :
    ∃ s : PrimeSpectrum D.Chart → G, ContinuousOn s (R.move p i).dom ∧
      ∀ z, s (c.song z) = f.val p i z := by
  obtain ⟨s,h,e⟩ := extend_specializing c.view c.song_dense (f.on p i).cont
    (U := (R.move p i).dom) (fun x m z z' u v => by
      rw [← inv_mul_eq_one]
      by_contra bad
      exact f.tiny ready m u v
        (isOpen_compl_singleton.mem_nhds (show 1 ∈ {_}ᶜ from Ne.symm bad)) rfl)
  exact ⟨s,h,fun z => e z (f.s.mem p i z)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack.Fleet

end
end
