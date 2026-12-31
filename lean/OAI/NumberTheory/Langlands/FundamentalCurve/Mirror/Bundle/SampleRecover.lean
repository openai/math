module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens.SampleLens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample.SampleWeight
public import OAI.NumberTheory.Langlands.ED.Code.Grid

/-!
# Recover frame action through sample cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

open Down Spindle Hull Sample

namespace Bundle

variable {C D : Ac.{0}} [Abel C] [Abel D] {G : AF C D} {X : C} {Y : D} (x : Lens G X Y)

/-- If a cut is available through the lens then so is the cut by finitely
many further zeros, expressed in membership form. -/
lemma restrict (hG : G.Exact) {Z T} (z : Lens G Z T)
    {U : Sb T} (hu : ∃ S, z.cut S = U)
    {I : Type} (g : I → Mor T Y) (hg : ∀ i, ∃ f, z.send x f = g i)
    (s : Finset I) :
    ∃ V, ∀ a, a ∈ z.cut V ↔ a ∈ U ∧ ∀ i ∈ s, g i a = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨V,h⟩ := hu
    exact ⟨V,by simp [h]⟩
  | @insert i s _ ih =>
    obtain ⟨V,h⟩ := ih
    obtain ⟨f,hf⟩ := hg i
    refine ⟨V ⊓ f.pull ⊥, fun a => ?_⟩
    rw [z.cut_inf hG,z.cut_pull x hG,hf,x.cut_bot,Sb.mem_inf,Mor.mem_pull,
      Sb.mem_bot,h,Finset.forall_mem_insert]
    tauto

variable [Space D] [Division] [TorsionData] [Phases]
variable {n J : Type} [Fintype n] [Fintype J]
variable (hG : G.Exact) (hm : G.Faithful)
variable {b : Bundle n Y} (hb : b.Valid)
variable (hs : ∀ c, ∃ f, x.send x f = Space.scalar Y c)
variable (hv : ∀ a, ∃ f, x.send x f = b.V a)

include hm hb hv in
lemma unmask (q : Query n J) (j : J) :
    ∃ f, ∀ a,
      (x.col (Col.num J)).send x f (b.map q a) =
        column (b.F q.p) (q.actual b.T) (b.twistAt q) (q.pt j) a := by
  obtain ⟨v,e⟩ := hv (along q.p q.a (q.pt j))
  have hi := x.unsend_iso x hm (e.symm ▸ hb.v_iso _)
  refine ⟨(Col.copies J X).proj j ≫ₐ hi.iso.inv, fun a => ?_⟩
  rw [Lens.send_seq _ x,x.send_copies_proj,Mor.seq_apply,proj_map,← e,
    ← Mor.seq_apply, ← Lens.send_seq]
  change (x.send x (hi.iso.hom ≫ₐ hi.iso.inv)) _ = _
  simp

variable [TorsionLaws]

omit [Fintype J] in
include hb in
lemma core (q : Query n J) (hp : q.p ≠ 0) {d} (hd : q.actual b.T = d)
    (anc : Fin d.toNat → J) (ha : ∀ k, q.pt (anc k) = anchor d k)
    (i : Fin d.toNat) :
    ∃ e : El Y → El (Sample.Source Y (q.actual b.T)),
      (∀ m, (∀ k, k ≠ i →
          column (b.F q.p) (q.actual b.T) (b.twistAt q) (q.pt (anc k)) m = 0) ↔ ∃ y, e y = m) ∧
      ∀ s y, column (b.F q.p) (q.actual b.T) (b.twistAt q) s (e y) =
        weight d i s • b.F q.p (s + offset d (b.twistAt q) i) y := by
  rw [hd]
  let e := bipro.incl (fun _ => Y) i
  have he s y : column (b.F q.p) d (b.twistAt q) s (e y) =
      weight d i s • b.F q.p (s + offset d (b.twistAt q) i) y := by simp [e,column]
  refine ⟨_, fun m => ?_, he⟩
  constructor
  · intro hz
    refine ⟨bipro.proj (fun _ => Y) i m, bipro.el_ext (fun k => ?_)⟩
    by_cases h : k = i
    · subst k; simp [e]
    rw [show e = _ from rfl,bipro.proj_incl_apply_ne _ h]
    have hk := hz k h
    rw [ha, column_anchor] at hk
    exact (hb.iso hp _).monic (by
      rw [Mor.map_zero]
      exact ((smul_eq_zero.mp hk).resolve_left (weight_anchor _ _)).symm)
  · rintro ⟨y,rfl⟩ k h
    rw [he,ha,weight_zero h.symm,zero_smul]

include hG hm hb hs hv in
lemma through_query (q : Query n J) (hp : q.p ≠ 0)
    (hq : ∃ S, (x.col (Col.num J)).cut S = b.scanner J q)
    {d} (hd : q.actual b.T = d)
    (anc : Fin d.toNat → J) (ha : ∀ k, q.pt (anc k) = anchor d k)
    (i : Fin d.toNat) (l r : J) (z : P)
    (hl : q.pt l + offset d (b.twistAt q) i = 0)
    (hr : q.pt r + offset d (b.twistAt q) i = z)
    (hl' : weight d i (q.pt l) ≠ 0) (hr' : weight d i (q.pt r) ≠ 0) :
    ∃ f, x.send x f = b.F q.p z := by
  let t := x.col (Col.num J)
  choose g hg using unmask x hm hb hv q
  obtain ⟨V,hV⟩ := restrict x hG t hq (fun k => t.send x (g (anc k)))
    (fun _ => ⟨_,rfl⟩) (Finset.univ.erase i)
  obtain ⟨e,he,hcol⟩ := core hb q hp hd anc ha i
  have shape a : a ∈ t.cut V ↔ ∃ y, b.map q (e y) = a := by
    rw [hV]
    simp only [t,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨⟨m,rfl⟩,h⟩
      obtain ⟨y,rfl⟩ := (he m).mp (by simpa only [hg] using h)
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨_,rfl⟩, by simpa only [hg] using (he (e y)).mpr ⟨y,rfl⟩⟩
  have get (j : J) (hj : weight d i (q.pt j) ≠ 0) :
      ∃ L, ∀ y, t.send x L (b.map q (e y)) =
        b.F q.p (q.pt j + offset d (b.twistAt q) i) y := by
    obtain ⟨s,hs⟩ := hs (weight d i (q.pt j))⁻¹
    refine ⟨g j ≫ₐ s, fun y => ?_⟩
    rw [Lens.send_seq _ x,Mor.seq_apply,hs,hg,hcol,Space.scalar_apply,inv_smul_smul₀ hj]
  obtain ⟨L,hL⟩ := get l hl'
  obtain ⟨R,hR⟩ := get r hr'
  rw [hl,hb.coordinates.norm hp] at hL
  rw [hr] at hR
  apply x.exists_send x hG hm _ (U := (bip.lift L R).push V)
  rw [t.cut_push _ hG,Lens.send_lift]
  ext a
  rw [Mor.mem_push,Mor.mem_graph]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨y,rfl⟩ := (shape _).mp hu
    simp [hL,hR]
  · intro h
    refine ⟨_, (shape _).mpr ⟨bip.fst.act a,rfl⟩, ?_⟩
    simp [hL,hR,h]

open Filter

omit [Division] [TorsionData] [Phases] [TorsionLaws] in
lemma add_two (d : ℤ) (z : P) (hz : ¬Period z) :
    ∃ (s : P) (t : Option (Option (Fin d.toNat)) → P),
      (∀ i, t (some (some i)) = anchor d i) ∧
      t none = s ∧ t (some none) = z+s ∧ Function.Injective (red ∘ t) := by
  obtain ⟨s,hs⟩ := (eventually_all.mpr (fun i =>
    (gen_ne (red (anchor d i))).and
      ((gen_add' z).eventually (gen_ne (red (anchor d i)))))).exists
  have h : red (z+s) ≠ red s := by simpa using hz
  refine ⟨s,fun i => i.elim s (fun j => j.elim (z+s) (anchor d)),fun _ => rfl,rfl,rfl,?_⟩
  rintro (_|(_|i)) (_|(_|j)) e
  · rfl
  · exact False.elim (h e.symm)
  · exact False.elim ((hs j).1 e)
  · exact False.elim (h e)
  · rfl
  · exact False.elim ((hs j).2 e)
  · exact False.elim ((hs i).1 e.symm)
  · exact False.elim ((hs i).2 e.symm)
  · exact congrArg some (congrArg some (anchor_inj d e))

omit [Division] [TorsionData] [Phases] [TorsionLaws] in
lemma enlarge {I : Type} [Fintype I] (t : I → P) (ht : Function.Injective (red ∘ t)) (N : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (e : I → J) (u : J → P), N < Fintype.card J ∧
      (∀ i, u (e i) = t i) ∧ Function.Injective (red ∘ u) := by
  obtain ⟨v,hv,he,-⟩ := exists_generic (Fin (N+1))
    (eventually_all.mpr (fun i => gen_ne (red (t i)))) gen_not_period
  refine ⟨I ⊕ Fin (N+1),inferInstance,Sum.inl,Sum.elim t v,by simp; omega,fun _ => rfl,?_⟩
  rintro (i|i) (j|j) h
  · exact congrArg _ (ht h)
  · exact False.elim (he j i h.symm)
  · exact False.elim (he i j h)
  · exact congrArg _ (hv h)

include hG hm hb hs hv in
/-- For a fixed nonzero probe, if all sufficiently good samples
are available, then the frame endomorphisms are available. -/
theorem recover {p} (hp : p ≠ 0)
    {Λ : Type} [Finite Λ] (T : Λ → Matrix n n ℤ)
    (hq : ∀ (J : Type) [Fintype J] (q : Query n J), q.p = p → q.Good 0 →
      q.Good b.T → (∀ l, q.Good (T l)) →
        ∃ S, (x.col (Col.num J)).cut S = b.scanner J q)
    (z : P) : ∃ f, x.send x f = b.F p z := by
  by_cases hz : Period z
  · have e := (hb.coordinates.pair hp).deck 0 hz
    rw [zero_add,hb.coordinates.norm hp] at e
    rw [e,show (1 : Mor Y Y) = aid Y from rfl, Space.smul_aid]
    exact hs _
  let M (l : Option (Option Λ)) := l.elim 0 (fun i => i.elim b.T T)
  obtain ⟨k,hk⟩ : ∃ k : ℤ, ∀ i, 0 < k + deg (M i) p := by
    exact (eventually_all.mpr (fun i => by
      filter_upwards [eventually_gt_atTop (-deg (M i) p)] with k hk using by omega)).exists
  let d := k + deg b.T p
  have hd : 0 < d := hk (some none)
  let m : Fin d.toNat := ⟨0, by omega⟩
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => k + deg (M i) p)).bddAbove
  obtain ⟨s,t,ha,hl,hr,ht⟩ := add_two d z hz
  obtain ⟨J,fJ,e,u,hn,he,hi⟩ := enlarge t ht B.toNat
  let q : Query n J := ⟨p, 0, k, -s - offset d 0 m, u⟩
  have good i : q.Good (M i) := by
    refine ⟨hp,hi,hk i,?_⟩
    have : q.actual (M i) ≤ B := hB ⟨i,rfl⟩
    omega
  have lift := hq J q rfl (good none) (good (some none)) (fun l => good (some (some l)))
  have off : offset d (b.twistAt q) m = -s := by simp [twistAt, q, twist, offset]
  refine through_query x hG hm hb hs hv q hp lift (d := d) rfl
    (fun i => e (some (some i))) (fun i => (he _).trans (ha i)) m (e none) (e (some none)) z
    ?_ ?_ ?_ ?_
  · rw [off]; simp [q,he,hl]
  · rw [off]; simp [q,he,hr]
  · change weight d m (u _) ≠ 0
    rw [he]
    apply weight_ne
    intro i _
    rw [← ha]
    intro h
    cases ht h
  · change weight d m (u _) ≠ 0
    rw [he]
    apply weight_ne
    intro i _
    rw [← ha]
    intro h
    cases ht h

end Bundle

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
