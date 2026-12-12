module

public import OAI.NumberTheory.Transcendence.Groups.Root.Basic

/-!
# Detecting the fundamental group via isogenies

The key construction for the root bridge will separate cocharacters
by connected covers. Here we develop the consequences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

variable {m : Type} [Fintype m] [DecidableEq m]
variable {H : Subgroup (GL m ℂ)} {p : H →* G}
variable {μ ν : ℂˣ → GL n ℂ}

/-- Separation key. For any intermediate lattice from coroots to
cocharacters, and any x outside it, we can lift the intermediate lattice
to some connected cover without lifting x. Also x can't be the difference
of conjugate cocharacters. -/
class Separation : Prop extends RootBasics where
  separate {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} (F : Frame G)
    (D : AddSubgroup (cocharacters F.T)) (hle : corootLattice F.L F.T ≤ D)
    (x : cocharacters F.T) (hx : x ∉ D) :
    (∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
       (H : Subgroup (GL m ℂ)) (p : H →* G), Isogeny p ∧
       (∀ y ∈ D, ∀ ν, IsCochar F.T ν → cocharDeriv ν = y.val → Lifts p ν) ∧
       (∀ ν, IsCochar F.T ν → cocharDeriv ν = x.val → ¬ Lifts p ν)) ∧
    ∀ y z : cocharacters F.T, y - z = x → ∀ g ∈ G,
      g.val * y.val * (g⁻¹).val ≠ z.val

/-- A cocharacter whose derivative is the h of an sl₂ triple. -/
def Triple (G : Subgroup (GL n ℂ)) (ν : ℂˣ → GL n ℂ) : Prop :=
  ∃ e ∈ lieOf G, ∃ f ∈ lieOf G, IsSl2Triple (cocharDeriv ν) e f

namespace Triple

lemma lifts [TorusTheory] (ht : Triple G ν) (hg : ZClosed (SetLike.coe G))
    (hν : IsCochar G ν) (hp : Isogeny p) : Lifts p ν := by
  obtain ⟨e,he,f,hf,ht⟩ := ht
  obtain ⟨S,hs,hle⟩ := (IsTorus.range_cochar _ hν.regular_hom).exists_isMaxTorus
    (G := G) (by rintro _ ⟨t,rfl⟩; exact hν.mem t)
  obtain ⟨τ,hτ,hd⟩ := TorusTheory.lift_sl2 hg hp.closed hp.connected p hp.regular
    hp.surjective hp.finite hs
    (cocharDeriv_mem _ hν.regular_hom (fun t => hle ⟨t,rfl⟩)) he hf ht
  exact ⟨τ,hτ,congrFun ((IsCochar.of_cod (p.comp τ) (hp.regular.comp hτ)).eq_of_deriv hν hd)⟩

lemma twisted (ht : Triple G ν) (hq : DefinedOver ℚ (SetLike.coe G))
    (hν : IsCochar G ν) (σ : GalC) : Triple G (Root.twisted σ ν) := by
  have hd := twist_cocharDeriv σ hν.regular (hν.twisted hq σ).regular (by simp [Root.twisted])
  obtain ⟨e,he,f,hf,h⟩ := ht
  refine ⟨_,twist_lieOf σ (hq σ (.rat σ)) he,_,twist_lieOf σ (hq σ (.rat σ)) hf,?_⟩
  rw [← hd]
  have eq (x y : Matrix n n ℂ) : ⁅twist σ x, twist σ y⁆ = twist σ ⁅x,y⁆ := by
    simp [LieRing.of_associative_ring_bracket]
  constructor
  · exact fun hz => h.1 (twist_injective σ (hz.trans (twist_zero σ).symm))
  · rw [eq,h.2]
  · rw [eq,h.3]; simp [two_smul]
  · rw [eq,h.4]; simp [two_smul]

lemma map [TangentTheory] (hg : ZClosed (SetLike.coe G)) (hp : Isogeny p)
    (τ : ℂˣ →* H) (hr : Regular τ) (ht : Triple H (fun t => (τ t).val)) :
    Triple G (fun t => (p (τ t)).val) := by
  have hi := (hp.closed.lieAPI.lieMap_injective_iff hg p hp.regular).mpr hp.finite
  obtain ⟨e,he,f,hf,h⟩ := ht
  have h' : IsSl2Triple (cocharLie τ hr) ⟨e,he⟩ ⟨f,hf⟩ := by
    rw [← TorusTheory.triple_iff (lieOf H).incl Subtype.val_injective]
    change IsSl2Triple (cocharLie τ hr).val e f
    rwa [coe_cocharLie]
  rw [← TorusTheory.triple_iff _ hi, lieMap_cocharLie,
    ← TorusTheory.triple_iff (lieOf G).incl Subtype.val_injective] at h'
  change IsSl2Triple (cocharLie _ _).val _ _ at h'
  rw [coe_cocharLie] at h'
  exact ⟨_,(lieMap p hp.regular ⟨e,he⟩).prop,_,(lieMap p hp.regular ⟨f,hf⟩).prop,h'⟩

end Triple

lemma IsCochar.prod_comm (h : IsCochar G μ) (h' : IsCochar G ν)
    (hc : ∀ s t, Commute (μ s) (ν t)) :
    IsCochar G (fun t => μ t * ν t) where
  regular := h.regular.mul h'.regular
  mul s t := by rw [h.mul,h'.mul,(hc t s).mul_mul_mul_comm]
  mem t := mul_mem (h.mem t) (h'.mem t)

lemma IsCochar.conj_pair [TorusTheory] (h : IsCochar G μ) (h' : IsCochar G ν)
    (hc : ∀ s t, Commute (μ s) (ν t)) (hg : ZClosed (SetLike.coe G)) (ht : IsMaxTorus G T) :
    ∃ g ∈ G, (∀ t, g * μ t * g⁻¹ ∈ T) ∧ ∀ t, g * ν t * g⁻¹ ∈ T := by
  let f : ℂˣ × ℂˣ →* GL n ℂ := {
    toFun x := μ x.1 * ν x.2
    map_one' := by simp [h.one,h'.one]
    map_mul' := by
      intro x y
      rw [Prod.fst_mul,Prod.snd_mul,h.mul,h'.mul,(hc y.1 x.2).mul_mul_mul_comm]
  }
  have hf : Regular f := (h.regular.comp regular_fst).mul (h'.regular.comp regular_snd)
  have ht' := IsTorus.range' (X := ℂˣ × ℂˣ)
    (by simpa using zIrreducible_univ_units.zConnected.prod zIrreducible_univ_units.zConnected)
    (diagonalizable_units.prod diagonalizable_units) f hf
  obtain ⟨g,hg,hconj⟩ := TorusTheory.conjugate_into hg ht ht'
    (by rintro _ ⟨x,rfl⟩; exact mul_mem (h.mem _) (h'.mem _))
  exact ⟨g,hg,fun t => hconj _ ⟨(t,1),by simp [f,h'.one]⟩,
    fun t => hconj _ ⟨(1,t),by simp [f,h.one]⟩⟩

namespace Frame

variable (F : Frame G)

/-- Universal property: π₁ corepresents additive coinvariants of
cocharacters modulo triples. -/
lemma universal {A : Type} [AddCommGroup A]
    (f : ∀ ν, IsCochar G ν → A)
    (hconj : ∀ ν (h : IsCochar G ν) g (hg : g ∈ G), f _ (h.conj hg) = f _ h)
    (hprod : ∀ μ ν (h : IsCochar G μ) (h' : IsCochar G ν) hc,
      f _ (h.prod_comm h' hc) = f _ h + f _ h')
    (ht : ∀ ν (h : IsCochar G ν), Triple G ν → f _ h = 0) :
    ∃ l : F.PiOne →+ A, ∀ ν x (hx : F.IsClass ν x), l x = f _ hx.1 := by
  choose τ hτ hd using IsCochar.exists_of_mem F.torus.toIsTorus
  let a (x) := f _ ((hτ x).mono F.le)
  have ha (x : cocharacters F.T) {ν} (h : IsCochar G ν) (he : cocharDeriv ν = x.val) : a x = f _ h := by
    obtain rfl := h.eq_of_deriv (hτ x) (he.trans (hd x).symm)
    rfl
  have hadd (x y) : a (x+y) = a x + a y := by
    refine (ha _ _ ?_).trans (hprod _ _ ((hτ x).mono F.le) ((hτ y).mono F.le)
      (fun s t => F.torus.commute ((hτ x).mem s) ((hτ y).mem t)))
    exact (cocharDeriv_prod _ _ (hτ x).regular_hom (hτ y).regular_hom).trans
      (congrArg₂ (· + ·) (hd x) (hd y))
  let l : cocharacters F.T →+ A := {
    toFun := a
    map_add' := hadd
    map_zero' := by simpa using (hadd 0 0).symm
  }
  have h0 : corootLattice F.L F.T ≤ l.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨χ,hx⟩
    apply ht
    obtain ⟨e,y,he,hy,ht⟩ := hx.triple
    exact ⟨e,lieOf_mono F.levi.le he.mem,y,lieOf_mono F.levi.le hy.mem,by rwa [hd]⟩
  refine ⟨QuotientAddGroup.lift _ _ h0, ?_⟩
  rintro ν _ ⟨h,g,hg,-,x,hx,rfl⟩
  exact (ha _ (h.conj hg) hx.symm).trans (hconj _ h _ hg)

variable [Separation]

lemma class_unique {x y} (hx : F.IsClass ν x) (hy : F.IsClass ν y) : x = y := by
  obtain ⟨h,g,hg,_,x,hx,rfl⟩ := hx
  obtain ⟨_,g',hg',_,y,hy,rfl⟩ := hy
  rw [← sub_eq_zero]
  change F.mkClass x - F.mkClass y = _
  rw [← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  by_contra hn
  apply (Separation.separate F _ le_rfl _ hn).2 x y rfl _ (mul_mem hg' (inv_mem hg))
  rw [hx,hy, ← cocharDeriv_conj (h.conj hg).regular]
  congr 1
  ext t : 1
  simp [mul_assoc]

def cls (h : IsCochar G ν) : F.PiOne :=
  (F.exists_class h).choose

lemma class_cls (h : IsCochar G ν) : F.IsClass ν (F.cls h) :=
  (F.exists_class h).choose_spec

lemma cls_conj (h : IsCochar G ν) {g} (hg : g ∈ G) :
    F.cls (h.conj hg) = F.cls h :=
  F.class_unique (F.class_cls _) ((F.class_cls _).conj hg)

lemma cls_congr {h : IsCochar G μ} {h' : IsCochar G ν} (he : ∀ t, μ t = ν t) :
    F.cls h = F.cls h' := by
  obtain rfl := funext he
  rfl

lemma cls_add_torus (h : IsCochar F.T μ) (h' : IsCochar F.T ν) :
    F.cls ((h.prod F.torus.toIsTorus h').mono F.le) =
      F.cls (h.mono F.le) + F.cls (h'.mono F.le) := by
  let x : cocharacters F.T := ⟨_,h.mem_deriv⟩
  let y : cocharacters F.T := ⟨_,h'.mem_deriv⟩
  have he : cocharDeriv (fun t => μ t * ν t) = (x+y).val := by
    rw [AddSubgroup.coe_add]
    dsimp only [x,y]
    have e := cocharDeriv_prod _ _ h.regular_hom h'.regular_hom
    rw [show ⇑h.hom = μ from rfl,show ⇑h'.hom = ν from rfl] at e
    exact e
  exact (F.class_unique (F.class_cls _) (F.class_of_mem (h.prod F.torus.toIsTorus h') _ he)).trans
    ((map_add F.mkClass _ _).trans (congrArg₂ (· + ·)
      (F.class_unique (F.class_of_mem h x rfl) (F.class_cls _))
      (F.class_unique (F.class_of_mem h' y rfl) (F.class_cls _))))

lemma cls_prod (h : IsCochar G μ) (h' : IsCochar G ν)
    (hc : ∀ s t, Commute (μ s) (ν t)) :
    F.cls (h.prod_comm h' hc) = F.cls h + F.cls h' := by
  obtain ⟨g,hg,h₁,h₂⟩ := h.conj_pair h' hc F.closed F.torus_max

  rw [← F.cls_conj _ hg, ← F.cls_conj h hg, ← F.cls_conj h' hg]
  refine (F.cls_congr ?_).trans (F.cls_add_torus ((h.conj hg).of_mem h₁)
    ((h'.conj hg).of_mem h₂))
  intro t
  simp [mul_assoc]

lemma separate (D : AddSubgroup F.PiOne) {x}
    (hc : F.IsClass ν x) (hx : x ∉ D) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
       (H : Subgroup (GL m ℂ)) (p : H →* G), Isogeny p ∧
       (∀ y ∈ D, ∀ μ, F.IsClass μ y → Lifts p μ) ∧ ¬ Lifts p ν := by
  obtain ⟨h,g,hg,hm,x,hde,rfl⟩ := hc
  have hle : corootLattice F.L F.T ≤ D.comap F.mkClass := by
    intro y hy
    change F.mkClass y ∈ D
    rw [show F.mkClass y = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy]
    exact D.zero_mem
  obtain ⟨m,im,dm,H,p,hp,hl,hn⟩ := (Separation.separate F _ hle x hx).1
  refine ⟨m,im,dm,H,p,hp,?_,fun hν =>
    hn _ ((h.conj hg).of_mem hm) hde.symm (hν.conj hp hg)⟩
  rintro _ hy μ ⟨hμ,a,ha,hm,y,hd,rfl⟩
  simpa [mul_assoc] using
    (hl y hy _ ((hμ.conj ha).of_mem hm) hd.symm).conj hp (inv_mem ha)

lemma cls_zero (h : IsCochar G ν) (ht : Triple G ν) : F.cls h = 0 := by
  by_contra hn
  obtain ⟨_,_,_,_,_,hp,-,hn⟩ := F.separate ⊥ (F.class_cls h) hn
  exact hn (ht.lifts F.closed h hp)

lemma canonical : F.Canonical where
  surjective := F.class_surjective
  unique := F.class_unique
  twist hG σ := by
    obtain ⟨l,hl⟩ := F.universal (fun ν h => F.cls (h.twisted hG σ))
      (fun ν h g hg => by
        refine (F.cls_congr ?_).trans (F.cls_conj _ (hG σ (.rat σ) hg))
        intro t
        simp [twisted])
      (fun μ ν h h' hc => by
        have hc' (s t) : Commute (twisted σ μ s) (twisted σ ν t) := by
          rw [Commute,SemiconjBy,twisted,twisted,← twist_mul,← twist_mul,(hc _ _).eq]
        refine (F.cls_congr ?_).trans (F.cls_prod _ _ hc')
        intro t
        simp [twisted])
      (fun ν h ht => F.cls_zero _ (ht.twisted hG h σ))
    exact ⟨l,fun ν x hx => by rw [hl _ _ hx]; exact F.class_cls _⟩

lemma pi_map (hp : Isogeny p) (E : Frame H) :
    ∃ f : E.PiOne →+ F.PiOne,
      ∀ τ : ℂˣ → H, ∀ x, E.IsClass (fun t => (τ t).val) x →
        F.IsClass (fun t => (p (τ t)).val) (f x) := by
  let q := G.subtype.comp p
  let push {ν} (h : IsCochar H ν) : IsCochar G (fun t => q (h.restrict t)) :=
    IsCochar.of_cod (p.comp h.restrict) (hp.regular.comp h.regular_restrict)
  obtain ⟨l,hl⟩ := E.universal (fun ν h => F.cls (push h))
    (fun ν h g hg => by
      let y : H := ⟨g,hg⟩
      refine (F.cls_congr ?_).trans (F.cls_conj _ (p y).prop)
      intro t
      change q (y * h.restrict t * y⁻¹) = _
      rw [map_mul,map_mul,map_inv]; rfl)
    (fun μ ν h h' hc => by
      have hc' (s t) : Commute (q (h.restrict s)) (q (h'.restrict t)) :=
        Commute.map (show Commute (h.restrict s) (h'.restrict t) from
          Subtype.ext (hc s t).eq) q
      refine (F.cls_congr ?_).trans (F.cls_prod _ _ hc')
      intro t
      exact map_mul q (h.restrict t) (h'.restrict t))
    (fun ν h ht => F.cls_zero _ (ht.map F.closed hp _ h.regular_restrict))
  exact ⟨l,fun τ x hx => by rw [hl _ _ hx]; exact F.class_cls (push _)⟩

end Frame

namespace Isogeny

variable [TangentTheory]

lemma lie_injective (hp : Isogeny p) (hg : ZClosed (SetLike.coe G)) :
    Injective (lieMap p hp.regular) :=
  (hp.closed.lieAPI.lieMap_injective_iff hg p hp.regular).mpr hp.finite

lemma comp (hp : Isogeny p) (hg : ZClosed (SetLike.coe G))
    {k : Type} [Fintype k] [DecidableEq k] {J : Subgroup (GL k ℂ)}
    {q : J →* H} (hq : Isogeny q) : Isogeny (p.comp q) where
  closed := hq.closed
  connected := hq.connected
  regular := hp.regular.comp hq.regular
  surjective := hp.surjective.comp hq.surjective
  finite := by
    rw [← hq.closed.lieAPI.lieMap_injective_iff hg (p.comp q) (hp.regular.comp hq.regular)]
    intro x y e
    rw [lieMap_comp _ hp.regular _ hq.regular, lieMap_comp _ hp.regular _ hq.regular] at e
    exact hq.lie_injective hp.closed (hp.lie_injective hg e)

lemma eq_of_cochar (hp : Isogeny p) (hg : ZClosed (SetLike.coe G))
    {f g : ℂˣ →* H} (hf : Regular f) (hh : Regular g)
    (he : ∀ t, (p (f t)).val = (p (g t)).val) :
    ∀ t, (f t).val = (g t).val := by
  have hd : cocharLie f hf = cocharLie g hh := by
    apply hp.lie_injective hg
    apply Subtype.ext
    rw [lieMap_cocharLie,lieMap_cocharLie,coe_cocharLie,coe_cocharLie]
    exact congrArg _ (funext he)
  apply congrFun
  apply (IsCochar.of_cod f hf).eq_of_deriv (IsCochar.of_cod g hh)
  rw [← coe_cocharLie _ hf, ← coe_cocharLie _ hh,hd]

end Isogeny

namespace Frame

variable [Separation] (F : Frame G)

lemma pi_injective_aux (hp : Isogeny p) (E : Frame H)
    (τ : ℂˣ → H) (x) (hc : E.IsClass (fun t => (τ t).val) x)
    (hz : F.IsClass (fun t => (p (τ t)).val) 0) :
    x = 0 := by
  by_contra hn
  obtain ⟨_,_,_,_,q,hq,-,hno⟩ := E.separate ⊥ hc hn
  obtain ⟨f,-,hf⟩ := F.crossing (hp.comp F.closed hq)
  obtain ⟨σ,hσ,he⟩ := (hf _ _ hz).mp (map_zero f)
  exact hno ⟨σ,hσ,hp.eq_of_cochar F.closed (f := q.comp σ) (hq.regular.comp hσ)
    hc.1.regular_restrict he⟩

lemma exact (hp : Isogeny p) (hl : ∀ σ, Lifts p (twisted σ μ)) (hd : Dominates p μ) :
    F.Exact p μ := by
  obtain ⟨c,hs,hc⟩ := F.crossing_d hp hl
  have crit {ν x} (h : F.IsClass ν x) : Lifts p ν ↔ x ∈ F.dGroup μ := by
    constructor
    · rintro ⟨τ,hτ,he⟩
      by_contra hn
      obtain ⟨m,_,_,J,q,hq,hql,hno⟩ := F.separate (F.dGroup μ) h hn
      obtain ⟨f,hf,hfe⟩ := hd q hq (fun σ => by
        have hw : IsCochar G (twisted σ μ) := by
          obtain ⟨w,hw,e⟩ := hl σ
          rw [← funext e]
          exact IsCochar.of_cod (p.comp w) (hp.regular.comp hw)
        obtain ⟨y,hy⟩ := F.exists_class hw
        exact hql y (AddSubgroup.subset_closure ⟨σ,hy⟩) _ hy)
      exact hno ⟨f.comp τ,hf.comp hτ,fun t =>
        (congrArg Subtype.val (hfe (τ t))).trans (he t)⟩
    · intro hx
      apply (hc _ _ h).mp
      rw [(QuotientAddGroup.eq_zero_iff _).mpr hx,map_zero]
  have hk : Injective c := by
    rw [injective_iff_map_eq_zero c]
    intro x hx
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨ν,h⟩ := F.class_surjective x
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((crit h).mp ((hc _ _ h).mp hx))
  refine ⟨crit, ⟨MulEquiv.ofBijective (AddMonoidHom.toMultiplicativeLeft c)
    ⟨hk,hs⟩⟩, ?_, ?_⟩
  · rw [← QuotientAddGroup.subsingleton_iff, ← MonoidHom.ker_eq_bot_iff]
    refine (Equiv.ofBijective c ⟨hk,hs⟩).subsingleton_congr.trans ?_
    change Subsingleton p.ker ↔ _
    exact ⟨fun _ => p.ker.eq_bot_of_subsingleton, fun h => by rw [h]; infer_instance⟩
  intro E
  obtain ⟨f,hf⟩ := F.pi_map hp E
  refine ⟨f,?_, le_antisymm ?_ ?_, hf⟩
  · rw [injective_iff_map_eq_zero f]
    intro x hx
    obtain ⟨τ,h⟩ := E.class_surjective x
    apply F.pi_injective_aux hp E h.1.restrict x h
    rw [← hx]
    exact hf _ _ h
  · rintro _ ⟨x,rfl⟩
    obtain ⟨τ,h⟩ := E.class_surjective x
    exact (crit (hf h.1.restrict _ h)).mp ⟨_,h.1.regular_restrict,fun _ => rfl⟩
  · intro x hx
    obtain ⟨ν,h⟩ := F.class_surjective x
    obtain ⟨τ,hτ,e⟩ := (crit h).mpr hx
    obtain ⟨y,hy⟩ := E.exists_class (IsCochar.of_cod τ hτ)
    rw [← funext e] at h
    exact ⟨y,F.class_unique (hf _ _ hy) h⟩

end Frame

theorem RootBridge.assemblyStep [Separation] : RootBridge where
  canonical F := F.canonical
  exact F _ hp _ _ hq hr hl := F.exact hp (hl.twisted hq hr)

end OAI.NumberTheory.Transcendence.Groups.Root
