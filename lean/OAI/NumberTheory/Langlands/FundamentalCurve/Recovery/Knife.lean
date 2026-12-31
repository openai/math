module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Bank
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Slit
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Carry
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-!
# Knife principle by state replay and return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow
open scoped Classical Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live}

section replays

variable {d : Model k P} {F : W.Frame d} (H : F.Sound)
variable {p : P.Move} {u z : P.Word} {c : Corner u.obj z.obj}
variable {X Y : Type} {ρ ρ' : X → d.R} {τ τ' : Y → d.R}

include H


private theorem plate (fresh : ∀ i, p i ∉ z.rows) (u : P.Word) (x : d.R) :
    ∃ (t : P.Word), ∃ hu f, Disjoint z.rows t.rows ∧ d.move p x = F.put (u.pair t hu) f := by
  obtain ⟨s,h⟩ := d.cover x
  obtain ⟨t,hu,e,l⟩ := Wires.Frame.spectator u (s.map p.emb)
  obtain ⟨_,hf⟩ := H.exists_put _ (d.mono l (d.move_mem p h))
  refine ⟨_,_,_,?_,hf.symm⟩
  rw [e]
  refine Disjoint.mono_right Finset.sdiff_subset (Finset.disjoint_right.mpr fun i hi => ?_)
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact fresh j

private theorem replay_eq (h : Replays Subtype.val d F.put p u z c ρ ρ')
    (k : Replays Subtype.val d F.put p u z c τ τ') {x y} (e : ρ x = τ y) :
    ρ' x = τ' y := by
  obtain ⟨_,_,_,hz,hf⟩ := plate H h.fresh u (ρ x)
  exact (h.replay _ _ _ hz _ hf).trans (k.replay _ _ _ hz _ (e ▸ hf)).symm

private theorem replay_zero (h : Replays Subtype.val d F.put p u z c ρ ρ')
    {x} (e : d.move p (ρ x) * F.put u c.e = 0) :
    ρ' x = 0 := by
  obtain ⟨t,hu,f,hz,hf⟩ := plate H h.fresh u (ρ x)
  have dead : (c.pad t.obj).e ≫ₐ f = 0 := H.inj (u.pair t hu) (by
    rw [H.seq,H.zero,Corner.pad_e,H.put_pad,← hf,e])

  have r : (c.pad t.obj).read f = 0 := by
    rw [Corner.read,← Corner.i_e_seq, ← Mor.seq_assoc _ f,dead]
    simp
  exact (h.replay _ _ _ hz _ hf).trans (by rw [r,H.zero])

end replays


variable {N : Type} {m : N → Model k P} {a : N} {D : Stage m}
variable {s : Scores A (m a).R} {F : W.Frame (m a)}
variable {K : Type} [Group K] [TopologicalSpace K] [MetricSpace (m a).R]

private def vaultAlg (c : Climate D a K) : Subalgebra k (m a).R where
  __ := c.vault
  algebraMap_mem' z := by simpa using c.read_mem (algebraMap k _ z)

open Cardinal

/-- Given a corner, construct the blade by replay and return. -/
private theorem blade_at (c : Climate D a K)
    (merges : D.Merges c.Dry)
    (H : F.Sound) (rect : F.Rect) (carry : F.CanCarry D a)
    {u z : P.Word} (b : Corner u.obj z.obj)
    (ok : b.Valid (fun _ _ => W.score.Strict))
    (p : D.Rows) {y v w : Finset P.I}
    (fix : ∀ i ∈ y ∪ (w ∪ v), p i = i)
    (hy : y ⊆ u.rows) (hd : Disjoint w v)
    (du : Disjoint u.rows (w ∪ v)) (duz : Disjoint u.rows z.rows)
    (fresh : ∀ i, p i ∉ z.rows)
    (blank : ∀ i ∈ z.rows, ∀ n s x, ¬ (D.color i).seed i n s x)
    (respect : ∀ x : c.vault,
      (c.push p x).val * F.put u b.e = F.put u b.e * (c.push p x).val * F.put u b.e)
    (h : c.vault) (dead : (c.push p h).val * F.put u b.e = 0) :
    ∃ B : c.Blade y v w, B.rho h = 0 := by
  have fw i (e : i ∈ w ∪ v) := fix i (Finset.subset_union_right e)
  have fp : (w ∪ v).map (D.rowMove p).emb = w ∪ v :=
    (p.map_congr _ (q:=1) fw).trans (Place.map_one _)

  have fvy : (v ∪ y).map p.emb = v ∪ y :=
    (Place.map_congr _ (q:=1) (fun i hi => fix i
      (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_right)
        Finset.subset_union_left hi))).trans (Place.map_one _)
  obtain ⟨r,hr⟩ := rect.canReplay H (vaultAlg c).val (D.rowMove p) u z b duz fresh
    (.inl respect)
  let R : c.vault →+* (m a).R := r.toRingHom
  have eq {x} (hx : x ∈ c.pal (w ∪ v)) : R x = x.val := by
    have hs := c.pal_supp hx
    refine (hr.disjoint hs (by rw [fp]; exact du.symm)).trans ?_
    exact ((m a).move_congr hs (q:=1) fw).trans ((m a).move_one _)
  let S : D.State := ⊥
  obtain ⟨T,t,ht⟩ := carry S p u z b ok duz fresh blank
    (.inl (fun x => respect (c.view x)))
  let i := t.comp S.incl
  have eqt (x : D.Chart) : T.values (i x) a = R (c.view x) :=
    replay_eq H ht.replays hr (x := S.incl x) (y := c.view x) rfl
  have dz : Disjoint (z.rows ∪ v) w := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_right.mpr fun j e => ?_,hd.symm⟩
    rw [← fw _ (Finset.subset_union_left e)]
    exact fresh j
  obtain ⟨f,_,_,mrg,_,ret⟩ := merges.return_ T (z.rows ∪ v : Finset _) w
    (mk_lt_aleph0.le.trans aleph0_le_continuum)
    (Pool.finite_small _) (Finset.disjoint_coe.mpr dz)

  have mem (x : D.word (v ∪ y)) :
      f.total (T.values (i x.val)) ∈ D.chartAlg := by
    have sx : S.incl x.val ∈ S.word (v ∪ y) := Stage.Obs.safe x.property
    have := ht.support sx
    rw [fvy] at this
    refine ⟨_,ret (i _).property this ?_⟩
    apply Finset.coe_subset.mpr
    apply Finset.union_subset Finset.subset_union_left
    intro j hj
    obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hj
    exact Finset.subset_union_right ((Finset.mem_union.mp h).resolve_right fun e => k (hy e))
  let M : D.word (v ∪ y) →ₐ[k] D.Chart :=
    (f.total.comp (T.values.comp (i.comp (D.word _).val))).codRestrict D.chartAlg mem
  let R' := (f.atModel a).toRingHom.comp R
  have via (x) (hx) : D.read a (M ⟨x,hx⟩) = R' (c.view x) :=
    congrArg (f.atModel a) (eqt x)
  have fold (x) (hx : x ∈ D.word (w ∪ v)) :
      D.read a (f.map x) = R' (c.view x) :=
    congrArg (f.atModel a) (eq (c.view_pal hx)).symm
  refine ⟨⟨f,M.toRingHom,R',?_,?_,mrg.fixes,via,fold⟩,?_⟩
  · exact fun x hx => c.read_inj ((via _ _).trans
      (fold x (D.word_mono Finset.subset_union_right hx)).symm)
  · intro x hx
    exact (congrArg (f.atModel a) (eq (c.pal_mono Finset.subset_union_left hx))).trans
      (mrg.fixes.fixed le_rfl (c.pal_supp hx))
  · exact (congrArg (f.atModel a) (replay_zero H hr dead)).trans (map_zero _)


private theorem park (D : Stage m) {s t : Finset P.I} (hs : s ⊆ t) :
    ∃ p : D.Rows, (∀ i ∈ s, p i = i) ∧ (∀ i, p i ∈ t → p i ∈ s) := by
  obtain ⟨q,f⟩ := D.row_avoiding _ (Pool.finite_small t)
  let p : Place (fun x : (s : Set P.I) => D.color x) D.color :=
    ⟨Function.Embedding.subtype _, fun _ => rfl⟩
  obtain ⟨r,h,k⟩ := p.extend_of_disjoint q (fun x y e => f y (e ▸ hs x.property))
  refine ⟨r, fun i hi => h ⟨i,hi⟩, fun i => ?_⟩
  by_cases b : i ∈ s
  · exact fun _ => (show r i = i from h ⟨_,b⟩).symm ▸ b
  · rw [k _ b]
    exact fun j => (f _ j).elim

private def clearRow (X : W.Live) : Token m where
  wire := X
  seed := fun _ _ _ _ => False
  valid := False.elim
  move _ := False.elim
  commute := False.elim

private theorem through [W.Laws] [Scores.Play (m a) s]
    {c : Climate D a K} (merges : D.Merges c.Dry)
    (H : F.Good s) (split : W.KerSplit)
    (rect : F.Rect) (carry : F.CanCarry D a)
    {y v w} {x} (hd : Disjoint w v) (scr : c.Scrim s y (w ∪ v) x) :
    ∃ B : c.Blade y v w, B.rho x = 0 := by
  obtain ⟨hx,U,g,yu,du,hg,mg,small,pres,dead⟩ := scr
  obtain ⟨l,u,d⟩ := Slit.exists_slit H split hg du mg

  let X : W.Live := ⟨l.Z,l.live H small⟩
  obtain ⟨i,color,fr⟩ := D.fresh_finset (l.u.rows ∪ (w ∪ v)) (clearRow X)
  let z := P.single X i (by rw [← D.wire,color]; rfl)
  have yu' : y ⊆ l.u.rows := yu.trans u
  have az : Disjoint (l.u.rows ∪ (w ∪ v)) z.rows := by simpa [z] using fr
  obtain ⟨p,f,k⟩ := park D (t := (l.u.rows ∪ (w ∪ v)) ∪ z.rows)
    ((Finset.union_subset_union yu' (Finset.Subset.refl (w ∪ v))).trans Finset.subset_union_left)
  have away j (hj : p j ∈ U) : p j ∈ y := by
    exact (Finset.mem_union.mp (k j
      (Finset.subset_union_left (Finset.subset_union_left (u hj))))).resolve_right
        (Finset.disjoint_left.mp du hj)
  refine blade_at c merges H.toSound rect carry (z:=z) l.c l.valid p f yu' hd d
    (az.mono_left Finset.subset_union_left) ?_ ?_ ?_ x ?_
  · intro j hj
    exact Finset.disjoint_right.mp az hj
      (Finset.union_subset_union yu' le_rfl (k j (Finset.subset_union_right hj)))
  · intro j hj n s x
    rw [show j = i from by simpa [z] using hj, color]
    exact id
  · intro r
    rw [mul_assoc]
    exact (l.emul (pres p away r _ l.zero)).symm
  · rw [c.push_congr (q:=1) hx (fun j hj => f j (Finset.subset_union_left hj)), c.push_one]
    exact dead _ l.zero


theorem HaveKnife.proved : HaveKnife := by
  intro G A k _ W P K _ _ N m a D _ F s _ _ _ ω f H stable split trim root
  obtain ⟨_,pure⟩ := f.pure
  have r := Wires.Frame.rect_of_stable stable
  have carry := pure.canCarry W.clearRoom H r (Wires.Frame.rotates_of_stable stable)
  have merges := ω.climate_merges f
  refine ⟨merges, ?_, ?_, ω.climate_rooted f root⟩
  · intro y v d h n
    exact through merges H split r carry (by simp) (ω.scrim_key f d (by simpa) n)
  · intro x y v w dxy dv dw t
    obtain ⟨b,h⟩ := through merges H split r carry
      (dw.symm.mono_right Finset.subset_union_right)
      (ω.scrim_trap f H split trim dxy
        (Finset.disjoint_union_right.mpr ⟨dw.mono_left Finset.subset_union_left,dv⟩) t)
    rw [map_sub,map_one,sub_eq_zero] at h
    exact ⟨b,h.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
