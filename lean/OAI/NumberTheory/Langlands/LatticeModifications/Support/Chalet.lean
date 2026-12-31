module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.March

/-!
# Fuel over free opens and affine huts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support

open Langlands
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

variable {A G : Space k} [Gr G] {H N : Subgroup G.BasePts}
variable {s t : Set X.BasePts}

variable {Q : Gr.FreeRep G} {a : Play G X} {r : Stride ⊤ N A}
variable [BM (Space k)] [Fog k]

variable [Good X] {F : Fuel k} {m i : ℤ}

lemma thin_points {u : Set X.Pt} (c : IsConstructible u) :
    Thin (tr u) i ↔ dimSet u ≤ dimBound i := by
  rw [Thin, wt_tr c, mass_le_int]

lemma thin_missing [Good Y] (j : Y ⟶ X) :
    Thin (Set.range (ptFn j))ᶜ i ↔
      dimSet (Set.range (ptMap j))ᶜ ≤ dimBound i := by
  change Thin (Set.range j.app)ᶜ _ ↔ _
  rw [← tr_range]
  have e (u : Set X.Pt) : (tr u)ᶜ = tr (uᶜ) := Set.ext fun _ => Iff.rfl
  rw [e, thin_points (cp_range j).compl]

lemma wt_loc (c : IsLocallyClosed s) :
    wt (Set.univ : Set (loc s).BasePts) = wt s := by
  have := loc_good c
  rw [← wt_inj (co s) isOpen_univ.cstr (patch c.cstr).inj.injOn,
    Set.image_univ, (patch c.cstr).range c]

lemma Hot.over (c : IsLocallyClosed s) (Y : Space k) [Good Y] :
    Hot F (cross (Set.univ : Set Y.BasePts) s) m i ↔ F.ok (Y ×ₛ loc s) m i := by
  have := loc_good c
  have sq : IsPullback (prod.map (𝟙 Y) (co s)) prod.snd prod.snd (co s) := by
    apply IsPullback.flip
    exact IsPullback.of_bot (prod.isPullback ..).flip rfl (prod.isPullback ..).flip
  have p := (patch c.cstr).base sq
  refine Hot.on (j := prod.map (𝟙 Y) (co s)) ?_
    (cross_lc isOpen_univ.isLocallyClosed c)
  rw [cross_pre, Set.preimage_univ, Set.univ_inter]
  exact p

lemma Hot.free [Box k] [Good Q.U] (c : IsLocallyClosed s)
    (hot : Hot F s m i) {z : ℤ} (dim : Thin s z)
    (high : Q.High (z-i+1)) :
    Hot F (cross (Set.univ : Set Q.U.BasePts) s) (m + Q.dim) (i + Q.dim) := by
  have := Box.good (k := k) Q.ι
  have := loc_good c
  let e := prod.map Q.j (𝟙 (loc s))
  have sq : IsPullback e prod.fst prod.fst Q.j := by
    apply IsPullback.flip
    exact IsPullback.of_bot (prod.isPullback ..) rfl (prod.isPullback ..)
  refine (over c _).mpr (F.high (Q.isOpen.base sq.flip) ((thin_missing e).mp ?_)
    ((F.prod _ Q.ι m i).mpr hot))
  have l : Thin (Set.univ : Set (loc s).BasePts) z := by
    rwa [Thin, wt_loc c]
  rw [show i + (Q.dim : ℤ) - 1 = (Q.dim : ℤ) - (z-i+1) + z by omega]
  refine (((thin_missing Q.j).mpr high).cross l).sub ?_
  intro p hp
  refine ⟨?_, trivial⟩
  rintro ⟨x, hx⟩
  exact hp ⟨duo x p.2, Prod.ext hx rfl⟩

lemma Hot.shelter {U B : Space k} [QP U] [QP B] [Good U] [Good B]
    {ι : Type} [Finite ι] {j : U ⟶ B} (hut : Hut j ι)
    {s : Set (X ×ₛ B).BasePts} (c : IsLocallyClosed s) :
    Hot F s m i ↔
    Hot F (ptFn (prod.map (𝟙 X) j) ⁻¹' s)
      (m + Nat.card ι) (i + Nat.card ι) := by
  let u := prod.map (𝟙 X) j
  have sq : IsPullback u prod.snd prod.snd j := by
    apply IsPullback.flip
    exact IsPullback.of_bot (prod.isPullback ..).flip rfl (prod.isPullback ..).flip
  have cp := c.preimage (rat_app u)
  have := loc_good c
  have := loc_good cp
  obtain ⟨v, pb⟩ := (patch c.cstr).pullback (g := u) (patch cp.cstr)
  -- pb: incl_pre, v, u, incl. sq: top u, left snd, right snd, bottom j
  exact (F.hut hut (pb.paste_horiz sq.flip) _ _).symm

lemma Hot.solutions [Good Y] (c : IsLocallyClosed s)
    {d} {R : X.BasePts → Set Y.BasePts}
    (cast : Casting d s R) (h : Hot F (graph s R) m i) :
    Hot F s m i := by
  refine via (cast.lc c) c Pol.fst (fun _ h => h.1) (d := d) ?_ h
  refine cast.transport (.self _) ?_
  intro x hx
  exact ⟨fun y hy => ⟨⟨hx, hy⟩, rfl⟩,
    fun _ _ _ _ e => congrArg Prod.snd e,
    by rintro ⟨z, y⟩ ⟨⟨_, h⟩, p⟩; change z = x at p; subst z; exact ⟨y, h, rfl⟩⟩

lemma Hot.reflect [Good Y] (c : IsLocallyClosed s) {v} (d : IsLocallyClosed v)
    {f : X.BasePts → Y.BasePts}
    (p : Pol s f) (bij : Set.BijOn f s v)
    (reflect : ∀ g, Set.MapsTo g v s →
      Pol v (fun y => f (g y)) → Pol v g)
    (hot : Hot F s m i) : Hot F v m i := by
  rcases v.eq_empty_or_nonempty with e|⟨y, hy⟩
  · exact e ▸ Hot.empty ..
  have : Nonempty X.BasePts := (bij.surjOn hy).nonempty
  refine transfer c d p ?_ bij.mapsTo bij.surjOn.mapsTo_invFunOn
    bij.invOn_invFunOn.1 bij.invOn_invFunOn.2 hot
  exact reflect _ bij.surjOn.mapsTo_invFunOn
    ((Pol.self v).congr (fun y hy => bij.invOn_invFunOn.2 hy))

namespace Bond

variable (b : Bond a Q Y) (d : Tone r Q)

omit [Good X] in
lemma tuned_cast [Good A] (l : r.Slice a s) :
    Casting l.d (b.field s) (b.tune d l.patch) := by
  have := Fog.qp d.P
  apply Casting.glue l.cast.pos
  intro y hy
  obtain ⟨V, o, vy, f, h, p, q, e⟩ := b.rep y
  refine ⟨V, o, vy, ?_⟩
  have c : Casting l.d (b.field s ∩ V) (fun y => r.solutions a l.patch (h y)) :=
    l.cast.base (q.mono Set.inter_subset_right)
      (fun y hy => (b.mem l.stable (f y) _).mp ((e y hy.2).symm ▸ hy.1))
  refine c.transport (d.reg.comp
    ((p.after .fst (fun _ h => h.1.2)).pair .snd)) ?_
  intro y hy
  have k : b.tune d l.patch y = _ := (e y hy.2) ▸ b.tuned d l.stay (f y) (h y)
  rw [k]
  exact (d.injective (f y)).injOn.bijOn_image

variable [Good Y] [QP Q.U] [Good Q.U] [Good A]

lemma moor (l : r.Slice a s)
    (h : Hot F (cross (Set.univ : Set Q.U.BasePts) l.patch)
      (m + Nat.card d.J) (i + Nat.card d.J)) :
    Hot F (b.field s) m i := by
  have := Fog.qp d.P
  have c := b.lc l.stable l.lc
  have cast := b.tuned_cast d l
  refine Hot.solutions c cast
    ((Hot.shelter d.hut (cast.lc c)).mpr ?_)
  let φ := prod.map (𝟙 Y) d.mark
  refine Hot.reflect (cross_lc isOpen_univ.isLocallyClosed l.lc')
    ((cast.lc c).preimage (rat_app φ)) (b.reg.sub.pair .fst) ?_ ?_ h
  · refine ⟨fun z hz => ⟨(b.mem l.stable ..).mpr (l.le hz.2),
      (b.tuned_mark d l.stay ..).mpr ⟨_, hz.2, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨u, x⟩ _ ⟨v, y⟩ _ e
      have : u = v := congrArg Prod.snd e
      subst v
      exact Prod.ext rfl (b.injective _ (congrArg Prod.fst e))
    · rintro ⟨y, u⟩ ⟨_, k⟩
      obtain ⟨x, hx, e⟩ := (b.tuned_mark d l.stay u y).mp k
      exact ⟨duo u x, ⟨trivial, hx⟩, Prod.ext e rfl⟩
  · intro g _ p
    exact p.two.pair (b.reflect _ _ _ p.two p.one)

variable [Good G] [Box k] [Sight k]

theorem twisted (F : Fuel k) (split : Splits N)
    (ap : IsPreirreducible (Set.univ : Set A.BasePts)) (hull : Hullable A)
    {w : ℤ} (aw : wt (Set.univ : Set A.BasePts) = ↑w)
    (st : a.Stays ⊤ s) (lc : IsLocallyClosed s)
    (bound : a.Large ⊤ s m) (modest : ∀ x ∈ s, r.Modest a x)
    {z : ℤ} (dim : Thin s z) (high : Q.High (z-i+1)) :
    Hot F (b.field s) (m + Q.dim - (w + Nat.card d.J))
      (i + Q.dim - (w + Nat.card d.J)) := by
  have c : IsClosed ((⊤ : Subgroup G.BasePts) : Set G.BasePts) := isClosed_univ
  have cn := r.closed c
  have n := split.nice cn
  have h := r.nice ap c n
  refine a.strata h s (fun t => Hot F (b.field t)
    (m + Q.dim - (w + Nat.card d.J)) (i + Q.dim - (w + Nat.card d.J))) ?_ ?_ ?_
    s (fun _ m => m) lc st
  · rw [b.field_empty]
    exact Hot.empty ..
  · intro t _ c k u cu ku p q
    rw [b.inter k] at p
    rw [b.diff k ku] at q
    exact Hot.excise (b.lc k c) (b.closed ku cu) p q
  intro t le c k jt
  obtain ⟨u, o, f, g, ⟨l⟩⟩ := r.slice a h n hull k c jt
    (fun _ hx => modest _ (le hx))
  refine ⟨u, o, f, g, b.moor d l ?_⟩
  have sub : t ∩ u ⊆ s := Set.inter_subset_left.trans le
  have small : Thin l.patch (z-w) := by
    have p := l.size.trans ((wt_mono sub).trans dim)
    rcases l.patch.eq_empty_or_nonempty with e|ne
    · rw [e]
      exact Thin.empty _
    obtain ⟨v, hv⟩ := wt_int ne
    rw [aw, hv, ← WithBot.coe_add, WithBot.coe_le_coe] at p
    rw [Thin, hv, WithBot.coe_le_coe]
    omega
  have low : a.Large N l.patch (m-w) :=
    fun x hx => r.orbit_bound a n aw.le (bound x (sub (l.le hx)))
  have eq t : t + (Q.dim : ℤ) - (w + Nat.card d.J) + Nat.card d.J = t-w+Q.dim := by omega
  rw [eq, eq]
  exact Hot.free l.lc' (a.split_hot F split cn l.stay l.lc' low (i-w))
    small (by rwa [sub_sub_sub_cancel_right])

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Bond
