import Vector::*;
import BuildVector::*;
import RegFile::*;
import RegFileZero::*;
import FIFO::*;
import FIFOF::*;
import SimpleBRAM::*;
import MulDiv::*;
import SpecialFIFOs::*;


typedef struct { Bit#(32) addr; Bool op; Vector#(4, Bool) byteEn; Bit#(32) data;  } Struct1 deriving(Eq, Bits);
typedef struct { Bit#(32) data;  } Struct2 deriving(Eq, Bits);

interface Module1;
    method Action enq_rqFromProc (Struct1 x_0);
    method ActionValue#(Struct1) deq_rqFromProc ();
    
endinterface

module mkModule1 (Module1);
    Reg#(Vector#(2, Struct1)) elt_rqFromProc <- mkReg(unpack(0));
    Reg#(Bit#(1)) enqP_rqFromProc <- mkReg(unpack(0));
    Reg#(Bit#(1)) deqP_rqFromProc <- mkReg(unpack(0));
    Reg#(Bool) empty_rqFromProc <- mkReg(True);
    Reg#(Bool) full_rqFromProc <- mkReg(unpack(0));
    // No rules in this module
    
    method Action enq_rqFromProc (Struct1 x_0);
        let x_1 = (full_rqFromProc);
        when (! (x_1), noAction);
        let x_2 = (elt_rqFromProc);
        let x_3 = (enqP_rqFromProc);
        let x_4 = (deqP_rqFromProc);
        elt_rqFromProc <= update (x_2, x_3, x_0);
        empty_rqFromProc <= (Bool)'(False);
        Bit#(1) x_5 = ((x_3) + ((Bit#(1))'(1'h1)));
        full_rqFromProc <= (x_4) == (x_5);
        enqP_rqFromProc <= x_5;
        
    endmethod
    
    method ActionValue#(Struct1) deq_rqFromProc ();
        let x_1 = (empty_rqFromProc);
        when (! (x_1), noAction);
        let x_2 = (elt_rqFromProc);
        let x_3 = (enqP_rqFromProc);
        let x_4 = (deqP_rqFromProc);
        full_rqFromProc <= (Bool)'(False);
        Bit#(1) x_5 = ((x_4) + ((Bit#(1))'(1'h1)));
        empty_rqFromProc <= (x_3) == (x_5);
        deqP_rqFromProc <= x_5;
        return (x_2)[x_4];
    endmethod
    
endmodule

interface Module2;
    method Action enq_rsToProc (Struct2 x_0);
    method ActionValue#(Struct2) deq_rsToProc ();
    
endinterface

module mkModule2 (Module2);
    Reg#(Vector#(2, Struct2)) elt_rsToProc <- mkReg(unpack(0));
    Reg#(Bit#(1)) enqP_rsToProc <- mkReg(unpack(0));
    Reg#(Bit#(1)) deqP_rsToProc <- mkReg(unpack(0));
    Reg#(Bool) empty_rsToProc <- mkReg(True);
    Reg#(Bool) full_rsToProc <- mkReg(unpack(0));
    // No rules in this module
    
    method Action enq_rsToProc (Struct2 x_0);
        let x_1 = (full_rsToProc);
        when (! (x_1), noAction);
        let x_2 = (elt_rsToProc);
        let x_3 = (enqP_rsToProc);
        let x_4 = (deqP_rsToProc);
        elt_rsToProc <= update (x_2, x_3, x_0);
        empty_rsToProc <= (Bool)'(False);
        Bit#(1) x_5 = ((x_3) + ((Bit#(1))'(1'h1)));
        full_rsToProc <= (x_4) == (x_5);
        enqP_rsToProc <= x_5;
        
    endmethod
    
    method ActionValue#(Struct2) deq_rsToProc ();
        let x_1 = (empty_rsToProc);
        when (! (x_1), noAction);
        let x_2 = (elt_rsToProc);
        let x_3 = (enqP_rsToProc);
        let x_4 = (deqP_rsToProc);
        full_rsToProc <= (Bool)'(False);
        Bit#(1) x_5 = ((x_4) + ((Bit#(1))'(1'h1)));
        empty_rsToProc <= (x_3) == (x_5);
        deqP_rsToProc <= x_5;
        return (x_2)[x_4];
    endmethod
    
endmodule

interface Module3; method ActionValue#(Struct2) memOp (Struct1 x_0);
                   
endinterface


module mkModule3#(function ActionValue#(Struct2) mmioExec(Struct1 _))
  (Module3);
    Reg#(Vector#(1024, Bit#(8))) mem <- mkReg(vec(8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0, 8'h0));
    
    // No rules in this module
    
    method ActionValue#(Struct2) memOp (Struct1 x_0);
        Bit#(32) x_1 = ((x_0).addr);
        let x_11 = ?;
        if (((((((((((x_1) == ((Bit#(32))'(32'h10012008))) || ((x_1) ==
        ((Bit#(32))'(32'h1001200c)))) || ((x_1) ==
        ((Bit#(32))'(32'h10012038)))) || ((x_1) ==
        ((Bit#(32))'(32'h10024018)))) || ((x_1) ==
        ((Bit#(32))'(32'h10024048)))) || ((x_1) ==
        ((Bit#(32))'(32'h1002404c)))) || ((x_1) ==
        ((Bit#(32))'(32'h2004000)))) || ((x_1) ==
        ((Bit#(32))'(32'h2004004)))) || ((x_1) ==
        ((Bit#(32))'(32'h200bff8)))) || ((x_1) ==
        ((Bit#(32))'(32'h200bffc)))) begin
        let x_2 <- mmioExec(x_0);
        x_11 = x_2;
        end else begin
        
            when (! (! ((x_1) < ((Bit#(32))'(32'h400)))), noAction);
            let x_10 = ?;
            if (! ((x_0).op)) begin
            
                let x_3 = (mem);
                Bit#(32) x_4 = ((x_0).addr);
                Bit#(32) x_5 =
                ({({({({((void)'(0'h0)),((x_3)[truncate((((x_4) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1)))])}),((x_3)[truncate(((x_4) +
                ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1)))])}),((x_3)[truncate((x_4) +
                ((Bit#(32))'(32'h1)))])}),((x_3)[truncate(x_4)])});
                x_10 = Struct2 {data : x_5};
            end else begin
            
                let x_6 = (mem);
                Bit#(32) x_7 = ((x_0).addr);
                Bit#(32) x_8 = ((x_0).data);
                Vector#(4, Bool) x_9 = ((x_0).byteEn);
                mem <= ((x_9)[(Bit#(2))'(2'h0)] ? (update
                (((x_9)[(Bit#(2))'(2'h1)] ? (update (((x_9)[(Bit#(2))'(2'h2)]
                ? (update (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6,
                truncate((((x_7) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))),
                ((((x_8)[31:8])[23:8])[15:8])[7:0])) : (x_6)),
                truncate(((x_7) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), (((x_8)[31:8])[23:8])[7:0])) :
                (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6, truncate((((x_7) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), ((((x_8)[31:8])[23:8])[15:8])[7:0])) :
                (x_6)))), truncate((x_7) + ((Bit#(32))'(32'h1))),
                ((x_8)[31:8])[7:0])) : (((x_9)[(Bit#(2))'(2'h2)] ? (update
                (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6, truncate((((x_7) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), ((((x_8)[31:8])[23:8])[15:8])[7:0])) :
                (x_6)), truncate(((x_7) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), (((x_8)[31:8])[23:8])[7:0])) :
                (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6, truncate((((x_7) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), ((((x_8)[31:8])[23:8])[15:8])[7:0])) :
                (x_6)))))), truncate(x_7), (x_8)[7:0])) :
                (((x_9)[(Bit#(2))'(2'h1)] ? (update (((x_9)[(Bit#(2))'(2'h2)]
                ? (update (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6,
                truncate((((x_7) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))),
                ((((x_8)[31:8])[23:8])[15:8])[7:0])) : (x_6)),
                truncate(((x_7) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), (((x_8)[31:8])[23:8])[7:0])) :
                (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6, truncate((((x_7) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), ((((x_8)[31:8])[23:8])[15:8])[7:0])) :
                (x_6)))), truncate((x_7) + ((Bit#(32))'(32'h1))),
                ((x_8)[31:8])[7:0])) : (((x_9)[(Bit#(2))'(2'h2)] ? (update
                (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6, truncate((((x_7) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), ((((x_8)[31:8])[23:8])[15:8])[7:0])) :
                (x_6)), truncate(((x_7) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), (((x_8)[31:8])[23:8])[7:0])) :
                (((x_9)[(Bit#(2))'(2'h3)] ? (update (x_6, truncate((((x_7) +
                ((Bit#(32))'(32'h1))) + ((Bit#(32))'(32'h1))) +
                ((Bit#(32))'(32'h1))), ((((x_8)[31:8])[23:8])[15:8])[7:0])) :
                (x_6))))))));
                x_10 = Struct2 {data : (Bit#(32))'(32'h0)};
            end
            x_11 = x_10;
        end
        return x_11;
    endmethod
    
endmodule

interface Module4; 
endinterface


module mkModule4#(function Action enq_rsToProc(Struct2 _),
  function ActionValue#(Struct2) memOp(Struct1 _),
  function ActionValue#(Struct1) deq_rqFromProc()) (Module4);
    
    
    rule processLd;
        let x_0 <- deq_rqFromProc();
        when (! ((x_0).op), noAction);
        let x_1 <- memOp(x_0);
        let x_2 <- enq_rsToProc(x_1);
        
    endrule
    
    rule processSt;
        let x_0 <- deq_rqFromProc();
        when ((x_0).op, noAction);
        let x_1 <- memOp(x_0);
        let x_2 <- enq_rsToProc(x_1);
        
    endrule
    
    // No methods in this module
endmodule


module mkSysMem#(function ActionValue#(Struct2) mmioExec(Struct1 _))
  (SysMem);
    Module1 m1 <- mkModule1 ();
    Module2 m2 <- mkModule2 ();
    Module3 m3 <- mkModule3 (mmioExec);
    Module4 m4 <- mkModule4 (m2.enq_rsToProc, m3.memOp, m1.deq_rqFromProc);
    
endmodule
