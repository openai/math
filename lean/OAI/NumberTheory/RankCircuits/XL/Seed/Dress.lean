module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Footprint
public import OAI.NumberTheory.RankCircuits.XL.Seed.Pin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K] {S T : Finset Nat.Primes}

namespace Hum

lemma sub_tint (χ η : Hum K) : (χ-η).tint = χ.tint - η.tint := by
  refine AddMonoidHom.ext (fun J ↦ ?_)
  induction J using D.induction with
  | zero => simp
  | add _ _ x y => rw [map_add,map_add,x,y]
  | neg _ x => rw [map_neg,map_neg,x]
  | atom v => rw [AddMonoidHom.sub_apply,atom,atom,atom,sub_ping]

omit [NumberField K] in
lemma On.clear {χ : Hum K} (h : χ.On S) : ClearSky K S := fun _ e ↦ (h _ e).glass

omit [NumberField K] in
lemma On.tag {χ : Hum K} (h : χ.On S) (s : S ⊆ T) {t : Tag} (bad : t.bad ⊆ T) :
    (χ - t.hum K).On T := by
  intro p hp
  have g := h p (mt (fun m ↦ s m) hp)
  exact g.sub (t.pure g.glass (fun e ↦ hp (bad e)))

variable [IsTotallyComplex K]

lemma correct (χ η : Hum K)
    {m : ℕ} {r : Nat.Primes} {t : Tag} (h : t.Pins m r)
    (x : χ.Pure r) (y : η.Pure r) {z} (hz : z ∈ knots m)
    (S : Finset Nat.Primes) :
    ∃ v : V K, v.p ∉ S ∧ χ.ping v = 0 ∧ η.ping v = 0 ∧ (t.hum K).ping v = z := by
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  obtain ⟨L,f,n,b,e⟩ := Emb.nest (χ.hush a ⊓ η.hush a)
    ((χ.hush_open a).inter (η.hush_open a))
  have : IsTotallyComplex L :=
    b.dark_iff.mpr fun g m ↦ by
      rw [e] at m
      exact a.dark_iff.mp ‹_› g m.1.1
  obtain ⟨B,g⟩ := clears L
  have q := quot_of_smooth (t.smooth (g.mono (Finset.subset_union_left (s₂ := t.bad)))
    Finset.subset_union_right)
  obtain ⟨l,hl,d⟩ := h.hit z hz
  have ml : loc r l ∈ b.den := by rw [e]; exact ⟨x l hl a,y l hl a⟩
  obtain ⟨w,⟨wf,u⟩,fresh,gk,gl⟩ :=
    ((q.find ⟨_,(t.hum L).tone ml⟩).and_eventually
      (V.p_cofinite.eventually ((fresh S).and ((glassy K).and (glassy L))))).exists
  obtain ⟨c,ec⟩ := send (v := w) rfl
  obtain ⟨s,rfl⟩ := b.trans c
  have fix : fr w.p ∈ (s • b).den := (gl.fixed _).mpr (by rwa [ec])
  rw [b.den_smul,e] at fix
  have f1 := (χ.hush_smul ..).mpr fix.1
  have f2 := (η.hush_smul ..).mpr fix.2
  refine ⟨post w.p (s • a),by rwa [post_p],?_⟩
  rw [χ.ping_eq gk _ rfl, η.ping_eq gk _ rfl,(t.hum K).ping_eq gk _ rfl,
    (gk.fixed _).mp f1.1,pow_one]
  refine ⟨f1.2, f2.2, ?_⟩
  have k := congrArg Subtype.val u
  rw [palette_val,atom,(t.hum L).ping_eq gl _ ec,wf,pow_one] at k
  exact k.trans d

variable {χ : Hum K} {A : Type} [AddCommGroup A] {q : D K →+ A}

/-- Can replace J with I where the cyclotomic tag matches χ(J) and
the footprint for χ minus tag is zero there, without changing q(J). -/
def Dress (χ : Hum K) (S : Finset Nat.Primes) (q : D K →+ A) (J : D K) :=
  ∀ᶠ r in cofinite, ∀ t : Tag, t.Pins χ.order r →
    ∀ (B : Type) (_ : AddCommGroup B) (b : D K →+ B),
    (χ - t.hum K).Footprint (insert r S) b →
      ∃ I, Away (over K (insert r S)) I ∧ q I = q J ∧ (t.hum K).tint I = χ.tint J ∧ b I = 0

lemma Dress.atom (ns : S.Nonempty) (h : χ.On S) (qf : χ.Footprint S q)
    (v : V K) (hv : v.p ∉ S) : χ.Dress S q v.atom := by
  have tone : χ.ping v ∈ knots χ.order := χ.tones_knots ▸ χ.ping_tone v
  obtain ⟨d,vd,hit⟩ := Tag.match_one v (h.clear _ hv) χ.order_pos
    ((knots_iff χ.order_pos).mp tone)
  filter_upwards [fresh (insert v.p (S ∪ d.bad))] with r hr t pin B inst b bf
  simp only [Finset.mem_insert, Finset.mem_union,not_or] at hr
  have pure := h r hr.2.1
  let T := insert r S ∪ d.bad
  have rs : insert r S ⊆ T := Finset.subset_union_left
  have s : S ⊆ T := (Finset.subset_insert ..).trans rs
  have ds : d.bad ⊆ T := Finset.subset_union_right
  have ts : t.bad ⊆ T := by
    rw [pin.bad]; exact Finset.singleton_subset_iff.mpr (rs (Finset.mem_insert_self ..))
  have vt : v.p ∉ T := by simp [T,Ne.symm hr.1,hv,vd]
  have tp : (t.hum K).ping v ∈ knots χ.order := by
    rw [t.ping _ (h.clear _ hv)]; exact pin.span _
  obtain ⟨w,wt,x,y,e⟩ := correct χ (d.hum K) pin pure (d.pure pure.glass hr.2.2)
    ((knots _).sub_mem tone tp) T

  have aw : Away (over K T) (v.atom+w.atom) :=
    (Away.atom (by simpa)).add (Away.atom (by simpa))
  refine ⟨_,aw.mono (over_mono rs), by rw [map_add,(qf.mono s).zero w wt x,add_zero],
    by rw [map_add, Hum.atom, Hum.atom, e, Hum.atom]; abel,?_⟩
  obtain ⟨C,cg,c,cf⟩ := footprint (ns.mono s) (h.tag s ds)
  apply cf.transfer (bf.mono rs) _ aw
  · simp only [map_add, Hum.atom, sub_ping, x, y, hit, e]
    abel
  · rw [map_add,cf.zero v vt (by rw [sub_ping,hit,sub_self]),
      cf.zero w wt (by rw [sub_ping,x,y,sub_self]),add_zero]
  · rw [sub_tint,sub_tint,sub_sub_sub_cancel_left]
    obtain ⟨n,u⟩ := (t.smooth (h.clear.mono s) ts).prod (d.smooth (h.clear.mono s) ds)
    refine ⟨n,fun x hx ↦ sub_eq_zero.mpr ?_⟩
    exact (congrArg Prod.fst (u x hx)).trans (congrArg Prod.snd (u x hx)).symm

lemma dress (ns : S.Nonempty) (h : χ.On S) (qf : χ.Footprint S q)
    {J : D K} (hj : Away (over K S) J) : χ.Dress S q J := by
  apply D.span_ind J
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ ↦ ⟨0,Away.zero _,by simp⟩
  · intro I J x y
    filter_upwards [x,y] with r x y t p B inst b m
    obtain ⟨_,a,c,d,e⟩ := x t p B inst b m
    obtain ⟨_,a',c',d',e'⟩ := y t p B inst b m
    exact ⟨_,a.add a', by simp [c,d,e,c',d',e']⟩
  · intro I x
    filter_upwards [x] with r x t p B inst b m
    obtain ⟨_,a,c,d,e⟩ := x t p B inst b m
    exact ⟨_,a.neg,by simp [c,d,e]⟩
  · exact fun v hv ↦ Dress.atom ns h qf v (mt mem_over.mpr (hj.notMem hv))

theorem reciprocity (ns : S.Nonempty) (h : χ.On S) :
    IsSmoothQuot (over K S) χ.palette := by
  obtain ⟨C,inst,c,f⟩ := footprint ns h
  apply f.promote
  intro J hj z
  obtain ⟨r,⟨t,p⟩,a⟩ :=
    ((Tag.pin_freq χ.order_pos).and_eventually (dress ns h f hj)).exists
  have s := Finset.subset_insert r S
  have bad : t.bad ⊆ insert r S := by simp [p.bad]
  obtain ⟨B,inst',b,m⟩ := footprint (ns.mono s) (h.tag s bad)
  obtain ⟨I,u,v,w,g⟩ := a t p B inst' b m
  rw [← v]
  refine m.transfer (f.mono s) ?_ u (by rw [sub_tint, AddMonoidHom.sub_apply,w,z,sub_zero]) g
  rw [sub_tint,sub_right_comm,sub_self,zero_sub]
  obtain ⟨n,k⟩ := t.smooth (h.clear.mono s) bad
  exact ⟨n,fun x hx ↦ by rw [AddMonoidHom.neg_apply,k x hx,neg_zero]⟩

end Hum

theorem fillElls : Ells := ⟨Hum.reciprocity⟩
