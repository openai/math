module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Join

/-!
# Supported readings on the vault
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow Sample PrimeSpectrum
open Set Topology
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {N : Type} {m : N → Model k P}
namespace Climate

variable {D : Stage m} {a : N} [MetricSpace (m a).R]
variable {K : Type} [Group K] [TopologicalSpace K]
variable (c : Climate D a K)


abbrev Sky := PrimeSpectrum c.vault

def fog (p : D.Rows) : c.Sky → c.Sky := comap (c.push p)
def orb (g : K) : c.Sky → c.Sky := comap (c.spin g)

@[fun_prop]
theorem fog_cont (p) : Continuous (c.fog p) := continuous_comap _

@[fun_prop]
theorem orb_cont (g) : Continuous (c.orb g) := continuous_comap _

@[simp] theorem fog_one (x) : c.fog 1 x = x := by
  ext; simp [fog, push_one]

@[simp] theorem orb_one (x) : c.orb 1 x = x := by
  ext; simp [orb, spin_one]

theorem fog_mul (p q x) : c.fog (p*q) x = c.fog q (c.fog p x) := by
  ext; simp [fog,push_mul]

theorem orb_mul (g h x) : c.orb (g*h) x = c.orb g (c.orb h x) := by
  ext; simp [orb,spin_mul]

theorem fog_orb (p g x) : c.fog p (c.orb g x) = c.orb g (c.fog p x) := by
  ext; simp [fog,orb,spin_push]

variable {M R : Type} [TopologicalSpace M] [TopologicalSpace R]

/-- A reading supported on a word. -/
def On (s : Finset P.I) (f : c.Sky → M) : Prop :=
  ∃ h : PrimeSpectrum (c.pal s) → M, Continuous h ∧
    ∀ x, h (comap (c.pal s).subtype x) = f x

variable {c} {s t : Finset P.I} {f : c.Sky → M}

theorem On.cont (h : c.On s f) : Continuous f := by
  obtain ⟨g,c,e⟩ := h
  exact (c.comp (continuous_comap _)).congr e

theorem On.post (h : c.On s f) {g : M → R} (hg : Continuous g) :
    c.On s (fun x => g (f x)) := by
  obtain ⟨u,r,e⟩ := h
  exact ⟨_,hg.comp r,fun x => congrArg g (e x)⟩

theorem On.pair (h : c.On s f) {g : c.Sky → R} (hg : c.On s g) :
    c.On s (fun x => (f x,g x)) := by
  obtain ⟨u,r,e⟩ := h
  obtain ⟨v,t,i⟩ := hg
  exact ⟨_,r.prodMk t,fun x => Prod.ext (e x) (i x)⟩

theorem on_pi {ι : Type} {F : ι → Type} [∀ i, TopologicalSpace (F i)]
    {g : c.Sky → (i : ι) → F i} (h : ∀ i, c.On s (fun x => g x i)) :
    c.On s g := by
  choose u r e using h
  exact ⟨_,continuous_pi r,fun x => funext fun i => e i x⟩

theorem On.mono (h : c.On s f) (st : s ⊆ t) : c.On t f := by
  obtain ⟨u,r,e⟩ := h
  exact ⟨_,r.comp (continuous_comap (Subring.inclusion (c.pal_mono st))),e⟩

theorem On.fog (h : c.On s f) (p) :
    c.On (s.map p.emb) (fun x => f (c.fog p x)) := by
  obtain ⟨u,r,e⟩ := h
  let F := ((c.push p).comp (c.pal s).subtype).codRestrict _ (fun x => c.push_pal p x.property)
  exact ⟨_,r.comp (continuous_comap F),fun x => e (c.fog p x)⟩

theorem On.orb (h : c.On s f) (g) : c.On s (fun x => f (c.orb g x)) := by
  obtain ⟨u,r,e⟩ := h
  let F := ((c.spin g).comp (c.pal s).subtype).codRestrict _ (fun x => c.spin_pal g x.property)
  exact ⟨_,r.comp (continuous_comap F),fun x => e (c.orb g x)⟩

theorem On.congr (h : c.On s f) {p q} (he : ∀ i ∈ s, p i = q i) (x) :
    f (c.fog p x) = f (c.fog q x) := by
  obtain ⟨u,r,e⟩ := h
  rw [← e,← e]
  apply congrArg u
  ext a
  change c.push p a.val ∈ x.asIdeal ↔ c.push q a.val ∈ x.asIdeal
  rw [c.push_congr a.property he]

theorem on_read [T3Space M] (d : Dial c.vault M) (h : d.In (c.pal s)) :
    c.On s d.read := by
  exact ⟨_,(d.into _ h).continuous_read,fun x =>
    Dial.Reads.eq_read (fun k a => (d.into _ h).reads _ k a)⟩

theorem On.dial [T2Space M] [IsTopologicalRing (m a).R] [Debit (m a).R] (h : c.On s f) :
    ∃ d : Dial c.vault M, d.In (c.pal s) ∧ ∀ x, d.read x = f x := by
  obtain ⟨u,r,e⟩ := h
  obtain ⟨d,g⟩ := tune_exists r
  exact ⟨d.map (c.pal s).subtype continuous_subtype_val,fun k => (d.ev k).property,
    fun x => by erw [Dial.map_read,g,e]⟩

theorem indep (d : Disjoint s t) (x : c.pal s) (y : c.pal t)
    (hx : x ≠ 0) (hy : y ≠ 0) : x.val * y.val ≠ 0 :=
  fun e => c.independent d x.property y.property
    (fun g => hx (Subtype.ext (Subtype.ext g))) (fun g => hy (Subtype.ext (Subtype.ext g)))
    (congrArg Subtype.val e)

theorem On.both [T2Space M] [T2Space R] (h : c.On s f) {g : c.Sky → R}
    (k : c.On t g) (d : Disjoint s t) (x y) :
    ∃ z, f z = f x ∧ g z = g y := by
  have cl := (isCompact_range (h.cont.prodMk k.cont)).isClosed
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,r⟩ := k
  have sub := closure_minimal (by
    rintro _ ⟨p,rfl⟩; exact ⟨p,Prod.ext (e p).symm (r p).symm⟩)
    (cl.preimage (hu.prodMap hv))
    (pair_dense (c.pal s).subtype (c.pal t).subtype (c.indep d)
      (comap (c.pal s).subtype x,comap (c.pal t).subtype y))
  obtain ⟨z,e'⟩ := sub
  exact ⟨z,(congrArg Prod.fst e').trans (e x),(congrArg Prod.snd e').trans (r y)⟩

theorem dense_spec {A B : Type} [CommRing A] [CommRing B] (u : A →+* B)
    (h : Function.Injective u) : DenseRange (comap u) := by
  rw [denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp h]
  exact bot_le

theorem dense_fog (p) : DenseRange (c.fog p) := dense_spec _ (c.push_isometry p).injective

theorem On.subtype [T2Space M] (h : c.On s f) (S : Set M) (hf : ∀ x, f x ∈ S) :
    c.On s (fun x => (⟨f x, hf x⟩ : S)) := by
  have cl := (isCompact_range h.cont).isClosed
  obtain ⟨g,hg,e⟩ := h
  have j z : g z ∈ S := by
    obtain ⟨y,r⟩ := closure_minimal (by rintro _ ⟨x,rfl⟩; exact ⟨x,(e x).symm⟩)
      (cl.preimage hg) (dense_spec (c.pal s).subtype Subtype.val_injective z)
    exact r ▸ hf y
  exact ⟨_,hg.subtype_mk j,fun x => Subtype.ext (e x)⟩

/-!
## Lift compact splitting to the vault
-/

theorem flex (D : Stage m) (s t : Finset P.I) :
    ∃ p : D.Rows, (∀ i ∈ s, p i = i) ∧ (∀ i ∉ s, p i ∉ t) := by
  obtain ⟨q,h⟩ := D.row_avoiding _ (Pool.finite_small (s ∪ t))
  obtain ⟨p,e,e'⟩ := Place.extend_of_disjoint (s := s)
    ⟨⟨Subtype.val,Subtype.val_injective⟩,fun _ => rfl⟩ q
    (fun i j g => h j (g ▸ Finset.subset_union_left i.property))
  exact ⟨p,fun i hi => e ⟨i,hi⟩,
    fun i hi hi' => h i (e' i hi ▸ Finset.subset_union_right hi')⟩

section
variable {T : Type} [Ring T] [MetricSpace T] [IsTopologicalRing T]

@[implicit_reducible]
private def sigmaComm (w : T) (d : Dial T M) : MeasurableSpace M where
  MeasurableSet' s := ∃ h : Event s, Commute (d.ev h) w
  measurableSet_empty := ⟨closedEvent isClosed_empty, by rw [d.empty]; exact .zero_left w⟩
  measurableSet_compl _ := by
    rintro ⟨h,e⟩
    exact ⟨h.compl, by rw [d.compl h]; exact (Commute.one_left w).sub_left e⟩
  measurableSet_iUnion s h := by
    have ha i : ∃ k : Event (accumulate s i), Commute (d.ev k) w := by
      induction i with
      | zero => simpa [Set.accumulate] using h 0
      | succ i ih =>
        obtain ⟨k,e⟩ := ih
        obtain ⟨l,u⟩ := h (i+1)
        rw [accumulate_succ, ← compl_compl (_ ∪ _), compl_union]
        refine ⟨(k.compl.inter l.compl).compl,?_⟩
        rw [d.compl (k.compl.inter l.compl),d.inter k.compl l.compl,d.compl k,d.compl l]
        exact (Commute.one_left w).sub_left (((Commute.one_left w).sub_left e).mul_left
          ((Commute.one_left w).sub_left u))
    choose k e using ha
    rw [← iUnion_accumulate]
    have lim := d.union_limit k monotone_accumulate
    exact ⟨MeasurableSet.iUnion k,tendsto_nhds_unique_of_eventuallyEq
      (lim.mul_const w) (lim.const_mul w) (.of_forall e)⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G]

private theorem recComm (w : T) (d : Dial T (G × G))
    (snd : ∀ {s : Set G} (h : Event s), Commute ((d.post continuous_snd).ev h) w)
    (ratio : ∀ {s : Set G} (h : Event s),
      Commute ((d.post (continuous_fst.mul continuous_snd.inv)).ev h) w)
    {s : Set (G × G)} (h : Event s) : Commute (d.ev h) w := by
  borelize G
  have y : @Measurable _ G (sigmaComm w d) _ Prod.snd := fun _ e => ⟨_,snd e⟩
  have x : @Measurable _ G (sigmaComm w d) _ Prod.fst := by
    have t : @Measurable _ G (sigmaComm w d) _ (fun p => p.1 * p.2⁻¹) :=
      fun _ e => ⟨_,ratio e⟩
    rw [show Prod.fst (α := G) (β := G) = (fun p => p.1 * p.2⁻¹) * Prod.snd from
      funext fun p => (inv_mul_cancel_right ..).symm]
    exact t.mul y
  have hg : borel (G × G) ≤ (inferInstance : MeasurableSpace (G × G)) :=
    le_of_eq BorelSpace.measurable_eq.symm
  have b : MeasurableSet s := hg _ h
  exact ((x.prodMk y) b).choose_spec

end

variable [IsTopologicalRing (m a).R] [Debit (m a).R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace.MetrizableSpace G]

private def drop (d : Dial c.vault M) := d.map c.vault.subtype continuous_subtype_val

omit [IsTopologicalRing (m a).R] [Debit (m a).R] in
private theorem drop_inj : Function.Injective (drop (c := c) (M := M)) := fun _ _ h =>
  Dial.ext fun k => Subtype.ext (congrArg (fun d => d.ev k) h)

omit [IsTopologicalRing (m a).R] [Debit (m a).R] in
private theorem down_in
    (d : Dial c.vault M) (h : d.In (c.pal s)) :
    (drop d).In (c.ice s) :=
  fun k => h k

/-- Compact splitting in terms of supported readings. -/
theorem Rooted.splitCompact (h : c.Rooted)
    (y z t : Finset P.I) (p q : D.Rows)
    (yz : Disjoint y z) (t' : Disjoint (y ∪ z) t)
    (py : y.map p.emb = z) (pz : z.map p.emb = t)
    (qy : ∀ i ∈ y, q i = i) (qz : ∀ i ∈ z, q i = p i)
    (e : c.Sky → G) (he : c.On (y ∪ z) e)
    (triangle : ∀ x, e x * e (c.fog p x) = e (c.fog q x)) :
    ∃ u, c.On y u ∧ ∀ x, e x = u x * (u (c.fog p x))⁻¹ := by
  obtain ⟨d,din,dr⟩ := he.dial
  obtain ⟨j,jin,jr⟩ := ((he.mono (Finset.subset_union_left (s₂ := t))).pair
    ((he.fog p).mono (by
      rw [Finset.map_union,py,pz]
      exact Finset.union_subset
        (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right))).dial
  have j₁ : j.post continuous_fst = d := Dial.ext_read fun x => by rw [Dial.post_read,jr,dr]
  have j₂ : j.post continuous_snd = d.map (c.push p) (c.push_isometry p).continuous :=
    Dial.ext_read fun x => by rw [Dial.post_read,jr,Dial.map_read,dr]; rfl
  have j₃ : j.post (continuous_fst.mul continuous_snd) =
      d.map (c.push q) (c.push_isometry q).continuous :=
    Dial.ext_read fun x => by rw [Dial.post_read,jr,Dial.map_read,dr]; exact triangle x
  obtain ⟨u,uin,l,lin,l₁,l₂,l₃⟩ := h y z t p q yz t' py pz qy qz _ (down_in d din)
    _ (down_in j jin) (congrArg drop j₁) (congrArg drop j₂) (congrArg drop j₃)
  have uv : u.In c.vault := by
    intro S k
    refine ⟨⟨_,uin k⟩,fun s w hw g => ?_⟩
    obtain ⟨r,ry,avo⟩ := flex D y s
    have snd {T : Set G} (aT : Event T) :
        Commute (((c.slide r l).post continuous_snd).ev aT) w := by
      change Commute (rmap D a r ((l.post continuous_snd).ev aT)) _
      rw [l₂]
      refine (m a).commute ((m a).move_mem _ (c.supp (c.row p (uin aT)))) (c.supp hw) ?_
      change Disjoint ((y.map p.emb).map r.emb) _
      rw [py]
      refine Finset.disjoint_left.mpr ?_
      intro i hi
      obtain ⟨_,hj,rfl⟩ := Finset.mem_map.mp hi
      exact avo _ (Finset.disjoint_right.mp yz hj)
    have ratio {T : Set G} (aT : Event T) :
        Commute (((c.slide r l).post (continuous_fst.mul continuous_snd.inv)).ev aT) w := by
      change Commute (rmap D a r ((l.post (continuous_fst.mul continuous_snd.inv)).ev aT)) _
      rw [l₃]
      exact (c.push r (d.ev aT)).property.2 hw g
    have h : Commute (rmap D a r ((l.post continuous_fst).ev k)) w :=
      recComm w (c.slide r l) snd ratio (Dial.pre continuous_fst k)
    rw [l₁] at h
    have e : rmap D a r (u.ev k) = u.ev k := ((m a).move_congr (c.supp (uin k))
      (q := 1) ry).trans ((m a).move_one _)
    exact e ▸ h
  have lv : l.In c.vault := by
    intro S k
    refine ⟨⟨_,lin k⟩,fun s w hw g => recComm w l (fun aT => ?_) (fun aT => ?_) k⟩
    · rw [l₂]; exact (c.rmap_mem p (uv aT)).2 hw g
    · rw [l₃]; exact (d.ev aT).property.2 hw g
  let U := u.into _ uv
  let L := l.into _ lv
  have fst : L.post continuous_fst = U := drop_inj l₁
  have snd : L.post continuous_snd = U.map (c.push p) (c.push_isometry p).continuous :=
    drop_inj l₂
  have rat : L.post (continuous_fst.mul continuous_snd.inv) = d := drop_inj l₃
  refine ⟨U.read, on_read U (fun k => uin k), fun x => ?_⟩
  have : U.read (c.fog p x) = (L.read x).2 := by
    rw [← L.post_read continuous_snd,snd,Dial.map_read]
    rfl
  rw [this,← fst,← dr,← rat]
  simp
