import SectorGrid
import SectorEight

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

def slot (i : Fin 4) (j : Fin 2) : Fin 8 := ⟨i.val+4*j.val,by omega⟩

def alpha (w : Four) (v : Fin 2 → ℝ) (k : Fin 8) := w ⟨k.val%4,by omega⟩*v ⟨k.val/4,by omega⟩

theorem weight_order (w : Four) (v : Fin 2 → ℝ) (f : Fin 8 → ℝ) :
    ws (alpha w v) f=ws w (fun i=>ws v (fun j=>f (slot i j))) := by
  simp only [ws,Fin.sum_univ_succ]
  change w 0*v 0*f 0+(w 1*v 0*f 1+(w 2*v 0*f 2+(w 3*v 0*f 3+
    (w 0*v 1*f 4+(w 1*v 1*f 5+(w 2*v 1*f 6+(w 3*v 1*f 7+0)))))))=
    w 0*(v 0*f 0+(v 1*f 4+0))+(w 1*(v 0*f 1+(v 1*f 5+0))+
    (w 2*(v 0*f 2+(v 1*f 6+0))+(w 3*(v 0*f 3+(v 1*f 7+0))+0)))
  ring

theorem weight_sum {w : Four} {v : Fin 2 → ℝ} (hw : ∑i,w i=1) (hv : ∑j,v j=1) :
    ∑k,alpha w v k=1 := by
  have h := weight_order w v (fun _=>1)
  simp_rw [ws_const hv,ws_const hw] at h
  simpa [ws] using h

theorem tetra_weights {p q r s : Point} {x y z : ℝ} (h : Tetra p q r s x y z) :
    ∃w : Four,(∀i,0≤w i) ∧ ∑i,w i=1 ∧ ws w (fun i=>(![p,q,r,s] i).x)=x ∧
      ws w (fun i=>(![p,q,r,s] i).y)=y ∧ ws w (fun i=>(![p,q,r,s] i).z)=z := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he,hx,hy,hz⟩ := h
  refine ⟨![a,b,c,d],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · rw [Fin.sum_univ_four]
    exact he
  · unfold ws
    rw [Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four]
    exact ⟨hx.symm,hy.symm,hz.symm⟩

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.weight_order
#print axioms KuramotoCore.Round12.SectorTrial.tetra_weights
