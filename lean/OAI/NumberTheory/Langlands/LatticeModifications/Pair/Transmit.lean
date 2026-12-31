module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TransmitterAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Emit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Transmission proof

After broadcasting, we want a signal detected by test columns.
First arrange space in a battery for a shrunken copy of each wire
participating on the passive side. Then run all the sensors in parallel.
Their signal at that small scale can be read both by a column and, after
replication, as a pad sensor. By the reception hypothesis its kernel
meets the tolerance required of a pad sensor. Thus the broadcast result
applies, and we can cut back down to our column with positive margin.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {I : Type} [Finite I] {n : ℕ}

namespace BroadcastBuild

open CategoryTheory.Langlands

structure Port (X s : S) where
  proj : Mor s X
  incl : Mor X s
  eq : incl ≫ₐ proj = aid X

structure Pack (n : ℕ) (T T' : S) (W : I → S) where
  s : S
  bat : len S s = 1
  D : S
  thin : Thin D n
  full : Port (D ⊗ₒ T) s
  cut : Port (D ⊗ₒ T') s
  port (i : I) : Port (D ⊗ₒ W i) s

section space

omit [Tensor S] in
lemma inputs [AllLengths S] {J : Type} [Fintype J] (Z : J → S)
    (h : (∑ j, len S (Z j)) ≤ 1) :
    ∃ s, len S s = 1 ∧ Nonempty (∀ j, Port (Z j) s) := by
  obtain ⟨d,hd⟩ := AllLengths.exists_len (C := S) _ (sub_nonneg.mpr h)
  let V : Option J → S := fun i => Option.elim i d Z
  refine ⟨bipro V, ?_, ⟨fun j => ⟨_, _, bipro.incl_proj V (some j)⟩⟩⟩
  refine (biproLen (biproData V)).trans ?_
  rw [finsum_eq_sum_of_fintype, Fintype.sum_option]
  exact (congrArg (· + _) hd).trans (sub_add_cancel ..)

lemma pack [AllLengths S] [TensorMeasured S] {B : ℝ} {T T' : S} {W : I → S}
    (hn : 1 ≤ n) (capacity : B + B + B * B ≤ n)
    (hT : len S T ≤ B) (hT' : len S T' ≤ B)
    (hW : ∀ i, len S (W i) ≤ B) (count : Nat.card I ≤ B) :
    Nonempty (Pack n T T' W) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨D,hD⟩ := AllLengths.exists_len (C := S) _ (one_div_nonneg.mpr pos.le)
  let := Fintype.ofFinite I
  let Z : Option (Option I) → S := fun i => Option.elim i T (Option.elim · T' W)
  have le : (∑ i, len S (Z i)) ≤ n := by
    rw [Fintype.sum_option, Fintype.sum_option, ← add_assoc]
    refine le_trans (add_le_add (add_le_add hT hT') ?_) capacity
    apply le_trans (Finset.sum_le_sum fun i _ => hW i)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right count ((by positivity : (0:ℝ) ≤ Nat.card I).trans count)
  have enough : (∑ i, len S (D ⊗ₒ Z i)) ≤ 1 := by
    simp only [len_tObj, ← Finset.mul_sum, hD, one_div]
    exact (inv_mul_le_one₀ pos).mpr le
  obtain ⟨s,hs,⟨p⟩⟩ := inputs _ enough
  refine ⟨⟨s,hs,D,?_,p none,p (some none),fun i => p (some (some i))⟩⟩
  refine (biproLen (biproData _)).trans ?_
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hD, one_div, mul_inv_cancel₀ pos.ne']

end space

variable {x : Hall.{u} S} {g : Booth x} {u : I → Sensor x.toBase}

lemma bipro_pos (sh : LinearShift x.cat) {Z : I → x.cat.ac}
    (h : ∀ i, g.station.grid.Pos (Z i)) : g.station.grid.Pos (bipro Z) := fun j =>
  Atom.Pos.at_bipro (a := x.atom (g.idx j)) sh (fun i => h i j)

namespace Pack

variable {T T' : S} {W : I → S}
  (p : Pack n T T' W)

def pieces (u : I → Sensor x.toBase) (v : ∀ i, Mor T (W i)) (i : I) :
    Mor (x.w (p.D ⊗ₒ T)) (u i).tgt :=
  x.w.map ((p.D ◁ₐ v i) ≫ₐ (p.port i).incl) ≫ₐ
    (x.cell p.s p.bat).hom ≫ₐ (u i).arrow

def burst (u : I → Sensor x.toBase) (v : ∀ i, Mor T (W i)) :
    Request x.toBase T where
  tgt := bipro (fun _ : Fin n => bipro (fun i => (u i).tgt))
  arrow := p.thin.emit (bipro.lift (p.pieces u v))

lemma burstSignal [TensorExact S] (good : g.Good)
    {r : I → ∀ i, Sb (g.station.wire i)} (hu : ∀ i, Sensor.Reads g (u i) (r i))
    (v : ∀ i, Mor T (W i)) (j : g.Label) :
    g.station.Signal j (p.burst u v).arrow
      (meet fun i => (g.station.wire j ◁ₐ v i).pull ((tRight (W i)).sub (r i j))) := by
  apply Thin.emit_signal p.thin good
  rw [amp_meet]
  refine Station.Signal.lift good fun i => ?_
  have m : (p.port i).incl.Monic := by
    apply Mor.Monic.of_seq (g := (p.port i).proj)
    rw [(p.port i).eq]
    exact (IsoA.refl _).hom_monic
  rw [← pull_amp, cyl_amp, ← cyl_monic _ m, ← Mor.seq_pull, ← wl_seq]
  exact Station.Signal.pre good (Station.Signal.cell good p.bat ((hu i).2 j)) _

lemma listen {P : Price x.cat} {χ} (hn : 1 ≤ n) (chg : IsCharge χ)
    (nat : x.toBase.Natural) (phase : ∀ s, P.High (-1/8) (x.cat.unpack (x.w s)))
    (v : ∀ i, Mor T (W i)) {R : S} (port : Port (p.D ⊗ₒ R) p.s) (j : Mor R T) :
    ∃ f, readback P χ (x.w.map j ≫ₐ (p.burst u v).arrow) =
      n • readback P χ (column u p.bat f) := by
  let f i := port.proj ≫ₐ (p.D ◁ₐ j) ≫ₐ (p.D ◁ₐ v i) ≫ₐ (p.port i).incl
  have eq : column u p.bat f =
      x.w.map port.proj ≫ₐ x.w.map (p.D ◁ₐ j) ≫ₐ bipro.lift (p.pieces u v) := by
    rw [bipro.seq_lift, bipro.seq_lift]
    simp only [column, f, pieces, AF.map_seq, Mor.seq_assoc]
  have re : x.w.map port.incl ≫ₐ x.w.map port.proj = aid _ := by
    rw [← AF.map_seq, port.eq, AF.map_aid]
  refine ⟨f, ?_⟩
  rw [eq, readback_drop P chg _ re (phase _)]
  change readback P χ (_ ≫ₐ p.thin.emit _) = _
  rw [Thin.emit_pre _ nat, Thin.emit_readback _ hn _ _ chg]

end Pack

/-- Readout predicate on two traces (ordered here f second). -/
def On (a e : ℝ) (f g : ℂ × ℝ × ℝ) : Prop :=
  (f.2.1 ≤ e ∧ f.2.2 ≤ e) ∧ (g.2.1 ≤ e ∧ g.2.2 ≤ e) ∧ a ≤ ‖f.1 - g.1‖

lemma On.shrink (hn : 1 ≤ n) {a δ : ℝ} {f g : ℂ × ℝ × ℝ}
    (h : On a (δ * a) (n • f) (n • g)) :
    On (a/n) (δ * (a/n)) f g := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  simp only [On, Prod.smul_fst, Prod.smul_snd, ← smul_sub] at h
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h
  simp only [On, ← mul_div_assoc, le_div_iff₀' pos, div_le_iff₀' pos]
  exact h

section program

variable {c : Base S} {t : Format} {y : Station c t} {χ : x.cat → ℂ}
  {d : Pad g.station y}

lemma viaSensor {a δ ε : ℝ} {q : Program y.box}
    {W : I → S} (p : Pack n (q.wire ⊗ₒ d.reg) (q.cut.obj ⊗ₒ d.reg) W)
    (v : ∀ i, Mor (q.wire ⊗ₒ d.reg) (W i))
    (hn : 1 ≤ n) (chg : IsCharge χ) (nat : x.toBase.Natural)
    (phase : ∀ s, g.price.High (-1/8) (x.cat.unpack (x.w s)))
    (send : d.Sends χ a ε (δ * a) q)
    (test : d.Sensor q (p.burst u v) ε) :
    Transmits u g.price χ (a/n) (δ * (a/n)) := by
  obtain ⟨f,hf⟩ := p.listen (u := u) hn chg nat phase v p.cut (q.cut.incl ▷ₐ d.reg)
  obtain ⟨g',hg⟩ := p.listen (u := u) hn chg nat phase v p.full (aid _)
  rw [AF.map_aid, Mor.aid_seq] at hg
  refine ⟨_, p.bat, f, g', ?_⟩
  change On _ _ (readback g.price χ (column u p.bat f))
    (readback g.price χ (column u p.bat g'))
  apply On.shrink hn
  rw [← hf, ← hg]
  obtain ⟨h₁,h₂,h₃⟩ := send _ test
  exact ⟨h₂,h₁,h₃⟩

variable [TensorMeasured S]

lemma extend_dist {X Y R : S} (q : Program Y) (hb : len S q.bat = 1)
    (U V : Sb (X ⊗ₒ Y ⊗ₒ R)) :
    (len S).sbDist (q.extendSecond U) (q.extendSecond V) ≤ (len S).sbDist U V := by
  have sc := tLeft_scales q.bat
  rw [hb] at sc
  apply ((len S).sbDist_pull ..).trans
  apply ((len S).sbDist_push ..).trans
  exact (sc.sbDist_eq U V).le

lemma fromSend [AllLengths S] {a δ ε B : ℝ} {q : Program y.box}
    (hn : 1 ≤ n) (capacity : B + B + B * B ≤ n)
    (chg : IsCharge χ) (nat : x.toBase.Natural)
    (phase : ∀ s, g.price.High (-1/8) (x.cat.unpack (x.w s)))
    (hb : len S q.bat = 1) (send : d.Sends χ a ε (δ * a) q)
    (good : g.Good) (sh : LinearShift x.cat)
    (small : len S (y.box ⊗ₒ d.reg) ≤ B) (count : Nat.card I ≤ B)
    {r : I → ∀ i, Sb (g.station.wire i)} (hu : ∀ i, Sensor.Reads g (u i) (r i))
    (v : I → Sb (y.box ⊗ₒ d.reg))
    (dist : ∀ j, (len S).sbDist (d.masks j t.box)
      (meet fun i => rectKer (r i j) (v i)) ≤ ε) :
    Transmits u g.price χ (a/n) (δ * (a/n)) := by
  have hT : len S (q.wire ⊗ₒ d.reg) ≤ B := by
    simpa only [len_tObj, Program.wire, hb, one_mul] using small
  have hT' : len S (q.cut.obj ⊗ₒ d.reg) ≤ B := by
    rw [len_tObj]
    rw [len_tObj] at hT
    exact (mul_le_mul_of_nonneg_right ((len S).sb_le q.cut) ((len S).nonneg _)).trans hT
  have hW (i) : len S (q.bat ⊗ₒ (v i).quot) ≤ B := by
    rw [len_tObj, hb, one_mul]
    exact ((len S).epic_le (v i).proj_epic).trans small
  obtain ⟨p⟩ := pack hn capacity hT hT' hW count
  apply viaSensor p (fun i => extendTest q (v i)) hn chg nat phase send
  exact {
    pos := bipro_pos sh fun _ => bipro_pos sh fun i => (hu i).1
    mask := by
      intro j
      have hg := p.burstSignal good hu (fun i => extendTest q (v i)) j
      simp only [← extend_rect, ← extend_meet] at hg
      rw [Station.Signal] at hg
      rw [hg, good.scale.sbDist_eq]
      exact (extend_dist q hb _ _).trans (dist j)
  }

end program
end BroadcastBuild

/-- Transmission follows from the quantitative pad estimates. -/
public theorem transmitter [QuantAPI] : TransmitterAPI.{u,v} where
  transmit s t K c δ hK hc hδ := by
    obtain ⟨ε,hε,a,ha,broad⟩ := Deal.broadcast.{u,v} s t hK hc hδ
    refine ⟨ε,hε,fun B => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (B + B + B * B))
    have pos := lt_of_le_of_lt (le_max_left ..) hn
    have num : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast pos)
    refine ⟨a/n, by positivity, ?_⟩
    intro S _ _ _ _ _ x y M _ I _ bank d g h χ ψ u Ω p sg sh r
    obtain ⟨q,hq,send⟩ := broad sg sh r
    obtain ⟨_,v,hu,dist⟩ := r.receives
    have chg : IsCharge χ := by
      obtain ⟨_,_,_,_,h,_⟩ := r.quote
      intro A X B t
      exact Complex.ext (h.1.range.1 t) (h.2.range.1 t)
    exact BroadcastBuild.fromSend num ((le_max_right ..).trans hn.le)
      chg r.natural r.phase hq send r.left r.shift r.capacity r.count hu v dist

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
