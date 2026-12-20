module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Airy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

/-- Central element of bounded order to split-sign representations. -/
structure Eye (p : Nat.Primes) (G : Type) [Group G] where
  z : G
  central : ∀ g, Commute z g
  order : z ^ 4 = 1
  cop : Nat.Coprime 4 p

namespace Eye
variable (e : Eye p G)

def lit (r : Dance G A) := r.fixed (Subgroup.zpowers e.z)

lemma mem_lit (x : A) : x ∈ e.lit r ↔ r e.z x = x := by
  rw [lit,fixed_powers,AddMonoidHom.mem_ker,delta_apply,sub_eq_zero]

lemma lit_stable (r : Dance G A) : r.Stable (e.lit r) :=
  fun g x hx ↦ (e.mem_lit _).mpr (by rw [r.commute (e.central g),(e.mem_lit x).mp hx])

def light (r : Dance G A) : Dance G (e.lit r) := r.sub (e.lit_stable r)

lemma bright (x : e.lit r) : e.light r e.z x = x :=
  Subtype.ext ((e.mem_lit _).mp x.2)

lemma light_size (r : Dance G A) :
    logSize (e.light r).still = logSize r.still := by
  let f : (e.light r).still → r.still := fun x ↦ ⟨x.val.val,
    fun g h ↦ congrArg (e.lit r).subtype (x.2 g h)⟩
  have bij : Bijective f :=
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg r.still.subtype h)),
      fun x ↦ ⟨⟨⟨x.val,fun g _ ↦ still_mem.mp x.2 g⟩,fun g h ↦ Subtype.ext (x.2 g h)⟩,rfl⟩⟩
  rw [logSize,logSize,Nat.card_congr (.ofBijective _ bij)]

lemma lit_cop : Nat.Coprime (Nat.card (Subgroup.zpowers e.z)) p := by
  rw [Nat.card_zpowers]
  exact e.cop.of_dvd_left (orderOf_dvd_of_pow_eq_one e.order)

def litMap (u : r.Sync s i) : e.lit r →+ e.lit s :=
  (i.comp (e.lit r).subtype).codRestrict _ (fun x ↦ u.map_fixed x.2)

lemma light_map (u : r.Sync s i) :
    (e.light r).Sync (e.light s) (e.litMap u) :=
  fun _ _ ↦ Subtype.ext (u ..)

lemma light_cost [Finite G] (h : Short r s t i j) (pale : Pale p C) :
    Short (e.light r) (e.light s) (e.light t) (e.litMap h.left) (e.litMap h.right) where
  left := e.light_map _
  right := e.light_map _
  inj _ _ eq := Subtype.ext (h.inj (congrArg (e.lit s).subtype eq))
  surj x := by
    obtain ⟨b,hb,y⟩ := h.right.reach_fixed _ e.lit_cop x.2 (pale.kills _) (h.surj _)
    exact ⟨⟨_,hb⟩,Subtype.ext y⟩
  exact b :=
    ⟨fun eq ↦ by
      obtain ⟨x,hx⟩ := (h.exact _).mp (congrArg (e.lit t).subtype eq)
      exact ⟨⟨_,(h.left.fixed_iff h.inj _ _).mp (hx.symm ▸ b.2)⟩,Subtype.ext hx⟩,
      by rintro ⟨a,rfl⟩; exact Subtype.ext (h.vanish _)⟩

lemma light_airy [Finite G] {Q : Subgroup G}
    (pale : Pale p A) (h : r.Airy Q) : (e.light r).Airy Q := by
  let U := Subgroup.zpowers e.z
  intro x hx
  have v : x.val ∈ r.fixed Q := (r.sync_sub (e.lit_stable r)).map_fixed hx
  obtain ⟨a,ha⟩ := h v
  refine Dance.cop_mem e.lit_cop ?_ ?_
  · refine ⟨⟨_,r.sweep_fixed U a⟩,Subtype.ext ?_⟩
    change (e.lit r).subtype ((r.sub (e.lit_stable r)).sweep Q _) = _ • x.val
    rw [(r.sync_sub _).map_sweep]
    have cx : (r.sweep Q) (r.sweep U a) = r.sweep U (r.sweep Q a) := by
      let _ := Fintype.ofFinite U
      rw [r.sweep_apply U,r.sweep_apply U,map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ (r.central_sweep Q (z := g.val) ?_ a).symm
      intro k _
      obtain ⟨i,hi⟩ := g.2
      exact hi ▸ (e.central k).zpow_left i
    exact cx.trans (ha.symm ▸ r.sweep_card U x.2)
  · rw [(pale.sub _).kills]
    exact zero_mem _

def dusk (r : Dance G A) : AddSubgroup A := (r e.z + AddMonoidHom.id _).ker

lemma dusk_mem (x : A) : x ∈ e.dusk r ↔ r e.z x = -x := eq_neg_iff_add_eq_zero.symm

lemma dusk_map (u : r.Sync s i) {x : A} (h : x ∈ e.dusk r) :
    i x ∈ e.dusk s := by
  rw [dusk_mem,← u,(e.dusk_mem _).mp h,map_neg]

lemma dusk_stable (r : Dance G A) : r.Stable (e.dusk r) :=
  fun g x hx ↦ (e.dusk_mem _).mpr (by
    rw [r.commute (e.central g),(e.dusk_mem _).mp hx,map_neg])

def shadow (r : Dance G A) : Dance G (e.dusk r) := r.sub (e.dusk_stable r)

def blot (r : Dance G A) : A →+ A :=
  (r e.z).comp (r e.z) + AddMonoidHom.id _ -
    (r e.z).comp ((r e.z).comp (r e.z) + AddMonoidHom.id _)

lemma blot_apply (x : A) :
    e.blot r x = (r e.z (r e.z x) + x) - r e.z (r e.z (r e.z x) + x) := rfl

lemma blot_dusk (x : A) : e.blot r x ∈ e.dusk r := by
  have q : r e.z (r e.z (r e.z (r e.z x))) = x := by
    rw [← r.mul,← r.mul,← r.mul,show e.z * e.z * e.z * e.z = e.z ^ 4 by simp [pow_succ], e.order]
    exact r.one _
  rw [dusk_mem,blot_apply,map_sub,map_add,map_add,q]
  abel

lemma blot_map (u : r.Sync s i) (x : A) :
    i (e.blot r x) = e.blot s (i x) := by
  rw [blot_apply,blot_apply,map_sub,u,map_add,u,u]

lemma blot_sync (r : Dance G A) : r.Sync r (e.blot r) := fun g x ↦ by
  simp only [blot_apply,map_sub,map_add,r.commute (e.central g)]

lemma blot_eq {x : A} (h : x ∈ e.dusk r) :
    e.blot r x = (4:ℕ) • x := by
  rw [blot_apply,(e.dusk_mem _).mp h,map_neg,(e.dusk_mem _).mp h,neg_neg,
      map_add,(e.dusk_mem _).mp h]
  abel

variable [Finite G] {Q : Subgroup G}

def Lucid (e : Eye p G) (r : Dance G A) (Q : Subgroup G) :=
  ∀ x ∈ r.fixed Q, e.blot r x ∈ (r.sweep Q).range

lemma Lucid.of_airy (e : Eye p G) (h : r.Airy Q) : e.Lucid r Q :=
  fun _ hx ↦ h ((e.blot_sync r).map_fixed hx)

lemma Lucid.shadow_airy {e : Eye p G} (l : e.Lucid r Q)
    (h : Pale p A) : (e.shadow r).Airy Q := by
  intro x hx
  have v : (e.shadow r).Sync r (e.dusk r).subtype := r.sync_sub _
  obtain ⟨a,ha⟩ := l _ (v.map_fixed hx)
  refine Dance.cop_mem (e.cop.mul_left e.cop) ?_ ?_
  · refine ⟨⟨_,e.blot_dusk a⟩,(e.dusk r).subtype_injective ?_⟩
    rw [v.map_sweep,map_nsmul]
    change (r.sweep Q) (e.blot r a) = _
    rw [← (e.blot_sync r).map_sweep,ha,e.blot_eq (e.blot_dusk _)]
    change _ • (e.blot r x.val) = _
    rw [e.blot_eq x.2,mul_smul]; rfl
  · rw [(h.sub _).kills]; exact zero_mem _

lemma Lucid.duet {e : Eye p G} (neg : ∀ x, r e.z x = -x)
    (l : e.Lucid s Q) (ord : Nat.card Q = p) (h : Pale p B) :
    (e.light (r.duet s)).Airy Q := by
  have v : (e.shadow s).Sync s (e.dusk s).subtype := s.sync_sub _
  let k := AddMonoidHom.compHom (M := A) (e.dusk s).subtype
  have wk : (r.duet (e.shadow s)).Sync (r.duet s) k := v.duet r
  have image (f) : k f ∈ e.lit (r.duet s) := by
    rw [mem_lit,duet_fix]
    intro x
    rw [neg,map_neg]
    exact ((e.dusk_mem _).mp (f x).2).symm
  have u : (r.duet (e.shadow s)).Sync (e.light (r.duet s)) (k.codRestrict _ image) :=
    fun g f ↦ Subtype.ext (wk g f)
  refine ((l.shadow_airy h).duet_right ord (h.sub _) r).push u ⟨?_,?_⟩
  · intro f g eq
    exact DFunLike.ext _ _ fun x ↦ Subtype.ext
      (DFunLike.congr_fun (show k f = k g from congrArg Subtype.val eq) x)
  · rintro ⟨f,hf⟩
    rw [mem_lit,duet_fix] at hf
    refine ⟨f.codRestrict _ (fun x ↦ ?_),rfl⟩
    rw [dusk_mem,← hf,neg,map_neg]

def Vivid (e : Eye p G) (r : Dance G A) (Q : Subgroup G) (g : G) :=
  ∀ x, r.sweep Q x = 0 → e.blot r x ∈ (r.delta g).range

lemma vivid (g : G)
    (neg : ∀ x, r.sweep Q x = 0 → r e.z x - x ∈ (r.delta g).range) :
    e.Vivid r Q g := by
  intro x hx
  rw [blot_apply]
  rw [← neg_sub]
  apply neg_mem
  apply neg
  rw [map_add,hx,← r.central_sweep Q (fun k _ ↦ e.central k),
    ← r.central_sweep Q (fun k _ ↦ e.central k),hx,map_zero,map_zero,add_zero]

lemma Vivid.lucid [Finite A] {e : Eye p G} {g : G}
    (v : e.Vivid r Q g) (gen : Subgroup.zpowers g = Q) (ord : Nat.card Q = p) :
    e.Lucid r Q :=
  r.transfer Q gen (e.blot_sync r) (fun _ ↦ e.blot_eq (e.blot_dusk _)) (ord ▸ e.cop) v

lemma Lucid.short {e : Eye p G} (l : e.Lucid r Q)
    (ses : Short r s t i j) (h : t.Airy Q) : e.Lucid s Q := by
  intro x hx
  obtain ⟨c,hc⟩ := h (ses.right.map_fixed hx)
  obtain ⟨y,rfl⟩ := ses.surj c
  obtain ⟨a,ha⟩ := (ses.exact (x - s.sweep Q y)).mp
    (by rw [map_sub,ses.right.map_sweep,hc,sub_self])
  obtain ⟨b,hb⟩ := l a ((ses.left.fixed_iff ses.inj _ _).mp
    (ha.symm ▸ sub_mem hx (s.sweep_fixed Q y)))
  exact ⟨i b + e.blot s y,by
    rw [map_add,← ses.left.map_sweep,hb,e.blot_map ses.left,ha,
      map_sub,(e.blot_sync s).map_sweep,sub_add_cancel]⟩

lemma Lucid.kernel {e : Eye p G} (l : e.Lucid r Q)
    (u : r.Sync s i)
    {g : G} (hg : g ∈ Q) (v : e.Vivid s Q g)
    (h : Pale p i.ker) (off : ∀ x, e.blot u.cok x = 0) :
    e.Lucid u.ker Q := by
  intro x hx
  obtain ⟨y,hy⟩ := l _ (u.in_ker.map_fixed hx)
  obtain ⟨a,ha⟩ := v (i y) (by
    rw [← u.map_sweep,hy,e.blot_map u,
      show i (i.ker.subtype x) = 0 from x.2,map_zero])
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (N := i.range) (e.blot s a)).mp
    ((e.blot_map u.out _).trans (off _))
  have hk : e.blot r (e.blot r y) - r.delta g b ∈ i.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,e.blot_map u,e.blot_map u,
      delta_apply,map_sub,u,hb,← ha,delta_apply,map_sub,(e.blot_sync s),sub_self]
  refine Dance.cop_mem (e.cop.mul_left e.cop) ?_ (by rw [h.kills]; exact zero_mem _)
  refine ⟨⟨_,hk⟩, i.ker.subtype_injective ?_⟩
  rw [u.in_ker.map_sweep,map_nsmul,e.blot_map u.in_ker]
  change r.sweep Q (_ - r.delta g b) = _
  rw [map_sub,delta_apply,map_sub,r.sweep_act Q hg,sub_self,sub_zero,
    ← (e.blot_sync r).map_sweep,← (e.blot_sync r).map_sweep,hy,
    e.blot_eq (e.blot_dusk _),e.blot_eq (e.blot_dusk _),mul_smul]
